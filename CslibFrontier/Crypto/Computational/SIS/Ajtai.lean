/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary.Decode
public import CslibFrontier.Crypto.Computational.CollisionResistant
public import CslibFrontier.Crypto.Computational.SIS.Basic
public import CslibFrontier.Foundations.Data.BitString.List
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Languages.Probabilistic.UniformNat.Residue
import CslibFrontier.Probability.StatisticalDistance.Product

/-!
# Ajtai's hash function and collision finding

Ajtai's function `ajtaiHash A x = A x mod q` on integer vectors is linear, so two distinct inputs
with the same hash differ by a nonzero kernel vector of `A`. When both inputs lie in `[0, β]^m`
the difference is a short integer solution with bound `β` (`IsAjtaiCollision.isSolution_sub`);
when both lie in `[-β, β]^m` it is one with bound `2 * β` (`isSolution_sub_of_abs_le`). No
primality assumption on `q` is needed.

`ajtaiCollisionExperiment q β F` draws a uniform `A ∈ ℤ_q^{n×m}`, and the typed finder `F` wins
when it returns a collision in `[0, β]^m`. The SIS solver `collisionToSIS F` returns the
difference of `F`'s pair, and `ajtaiAdvantage_le_sisAdvantage` bounds the collision-finding
advantage by its SIS advantage for every modulus, dimension, bound and finder. For a family-level
typed finder `F : P.AjtaiFinder`, `isPPT_collisionToSIS` certifies `collisionToSIS` as a uniform
strict PPT SIS solver with no extra assumptions on `P`, and `ajtaiAdvantage_negligible_of_sis`
derives negligible collision-finding advantage in `[0, β]^m` under `SIS P`.

Ajtai's hash family of [GoldreichGoldwasserHalevi1996], Section 3, hashes a string
`s ∈ {0,1}^m`, here a word of length `m`, to `A s mod q` under a uniform key `A` (`ajtaiSetup`,
`ajtaiWordHash`). Their Theorem 2, that the family is collision resistant when SIS is hard, is
`SIS.collisionResistantForOn_ajtaiWordHash`. For a SIS parameter family `P` with bound at least
`1` and with `P.m` computable in polynomial time, `SIS P` gives `CollisionResistantForOn` for the
family against uniform strict PPT finders. The reduction `ajtaiWordCollisionToSIS` is
`collisionToSIS` applied to the finder's words read as 0/1 vectors, and
`isPPT_ajtaiWordCollisionToSIS` proves it efficient from the finder's certificate. SIS is
assumed; its worst-case hardness ([Ajtai1996], Theorem 1) is not formalized.

To discharge the efficiency requirements of [BonehShoup2023], Definitions 2.9 and 8.2 (pp. 30,
290–291), this module also certifies:
* message-space recognition (`ajtaiWordValid`, `computableInPolyTime_ajtaiWordValid`),
* digest encoding and digest-space recognition (`SIS.encodeResidueVec`, `ajtaiDigestValid`,
  `ajtaiDigestValid_eq_true_iff`, `computableInPolyTime_ajtaiDigestValid`),
* deterministic polynomial-time hash evaluation and collision verification
  (`computableInPolyTime_ajtaiWordHash`, `computableInPolyTime_isCollisionFor_ajtaiWordHash`,
  `isPPTOn_collisionExperiment_ajtaiWordHash`),
* exact uniform strict-PPT key generation for power-of-two moduli `P.q κ = 2 ^ w κ`
  (`ajtaiSetupPowTwo`, `eval_ajtaiSetupPowTwo`, `isPPTOn_ajtaiSetupPowTwo`,
  `isPPTOn_collisionGame_ajtaiWordHash_powTwo`), and
* approximate uniform strict-PPT key generation for arbitrary positive binary moduli `P.q`
  (`ajtaiSetupApprox`, `closeTo_ajtaiSetup_ajtaiSetupApprox`, `isPPTOn_ajtaiSetupApprox`,
  `isPPTOn_collisionGame_ajtaiWordHash_approx`), together with collision resistance under that
  approximate PPT setup (`SIS.collisionResistantForOn_ajtaiWordHash_approxSetup`).

## Main definitions

* `Cslib.Crypto.ajtaiHash`: Ajtai's linear hash function on integer vectors.
* `Cslib.Crypto.IsAjtaiCollision`: a collision in `[0, β]^m`.
* `Cslib.Crypto.ajtaiCollisionExperiment`: the typed collision-finding experiment at one instance.
* `Cslib.Crypto.collisionToSIS`: the SIS solver built from a typed collision finder.
* `Cslib.Crypto.SISParams.AjtaiFinder`, `Cslib.Crypto.SISParams.AjtaiFinder.IsPPT`: family-level
  typed collision finders and their uniform strict PPT efficiency predicate.
* `Cslib.Crypto.SIS.encodeResidueVec`: canonical framed binary encoding of a residue vector in
  `ℤ_q^n`.
* `Cslib.Crypto.binaryVec`: a word read as a 0/1 integer vector.
* `Cslib.Crypto.ajtaiSetup`, `Cslib.Crypto.ajtaiWordHash`, `Cslib.Crypto.ajtaiWordValid`,
  `Cslib.Crypto.ajtaiDigestValid`: Ajtai's hash family on words for a SIS parameter family and its
  message- and digest-space recognizers.
* `Cslib.Crypto.ajtaiWordCollisionToSIS`: the SIS solver built from a word collision finder.
* `Cslib.Crypto.ajtaiSetupPowTwo`, `Cslib.Crypto.ajtaiSetupApprox`: exact (for `q = 2 ^ w`) and
  approximate (for arbitrary positive binary `q`) strict-PPT key generators for `ajtaiSetup`.

## Main results

* `Cslib.Crypto.IsAjtaiCollision.isSolution_sub`, `Cslib.Crypto.isSolution_sub_of_abs_le`:
  collisions give short integer solutions.
* `Cslib.Crypto.ajtaiAdvantage_le_sisAdvantage`,
  `Cslib.Crypto.succProbability_collisionGameFor_ajtaiWordHash_le`: at one instance, the
  collision-finding success is at most the SIS advantage of the reduction.
* `Cslib.Crypto.isPPT_collisionToSIS`, `Cslib.Crypto.ajtaiAdvantage_negligible_of_sis`: uniform
  strict PPT certificate for `collisionToSIS` and negligible `[0, β]^m` collision advantage under
  `SIS P`.
* `Cslib.Crypto.isPPT_ajtaiWordCollisionToSIS`: the word-collision reduction is a PPT SIS solver.
* `Cslib.Crypto.SIS.collisionResistantForOn_ajtaiWordHash`: Ajtai's hash family is collision
  resistant under SIS ([GoldreichGoldwasserHalevi1996], Theorem 2).
* `Cslib.Crypto.computableInPolyTime_ajtaiWordValid`, `Cslib.Crypto.ajtaiDigestValid_eq_true_iff`,
  `Cslib.Crypto.computableInPolyTime_ajtaiDigestValid`,
  `Cslib.Crypto.computableInPolyTime_ajtaiWordHash`,
  `Cslib.Crypto.computableInPolyTime_isCollisionFor_ajtaiWordHash`,
  `Cslib.Crypto.isPPTOn_collisionExperiment_ajtaiWordHash`: efficiency certificates for message and
  digest recognition, hash evaluation, and the collision experiment.
* `Cslib.Crypto.eval_ajtaiSetupPowTwo`, `Cslib.Crypto.isPPTOn_ajtaiSetupPowTwo`,
  `Cslib.Crypto.isPPTOn_collisionGame_ajtaiWordHash_powTwo`: exact strict-PPT key generation and
  collision game for power-of-two moduli.
* `Cslib.Crypto.closeTo_ajtaiSetup_ajtaiSetupApprox`, `Cslib.Crypto.isPPTOn_ajtaiSetupApprox`,
  `Cslib.Crypto.isPPTOn_collisionGame_ajtaiWordHash_approx`,
  `Cslib.Crypto.SIS.collisionResistantForOn_ajtaiWordHash_approxSetup`: approximate strict-PPT key
  generation, statistical-distance bound, and collision resistance for arbitrary positive binary
  moduli.

## References

* [M. Ajtai, *Generating Hard Instances of Lattice Problems*][Ajtai1996]
* [O. Goldreich, S. Goldwasser, S. Halevi, *Collision-Free Hashing from Lattice
  Problems*][GoldreichGoldwasserHalevi1996]
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023]
-/
@[expose] public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped _root_.Matrix NNReal

variable {n m q : ℕ}

/-- Ajtai's linear hash function `x ↦ A x mod q` on integer vectors. Its kernel is the lattice
`Λ(ν, q)` of [Ajtai1996] ("The definition of the random class", p. 4), where `ν` lists the
columns of `A`. -/
def ajtaiHash (A : Matrix (Fin n) (Fin m) (ZMod q)) (x : Fin m → ℤ) : Fin n → ZMod q :=
  A *ᵥ (Int.cast ∘ x)

/-- Ajtai's hash function is additive. -/
theorem ajtaiHash_sub (A : Matrix (Fin n) (Fin m) (ZMod q)) (x y : Fin m → ℤ) :
    ajtaiHash A (x - y) = ajtaiHash A x - ajtaiHash A y := by
  rw [ajtaiHash, ajtaiHash, ajtaiHash, ← Matrix.mulVec_sub]
  exact congrArg (A *ᵥ ·) (funext fun i => Int.cast_sub (x i) (y i))

/-- Distinct inputs in `[-β, β]^m` with the same Ajtai hash differ by a short integer solution
with bound `2 * β`. -/
theorem isSolution_sub_of_abs_le {A : Matrix (Fin n) (Fin m) (ZMod q)} {β : ℕ}
    {x y : Fin m → ℤ} (hxy : x ≠ y) (hx : ∀ i, |x i| ≤ β) (hy : ∀ i, |y i| ≤ β)
    (h : ajtaiHash A x = ajtaiHash A y) :
    SIS.IsSolution A (2 * β) (x - y) :=
  ⟨sub_ne_zero.mpr hxy, fun i => by
    have hx' := abs_le.mp (hx i)
    have hy' := abs_le.mp (hy i)
    simp only [Pi.sub_apply, Nat.cast_mul, Nat.cast_ofNat, abs_le]
    omega,
    show ajtaiHash A (x - y) = 0 by rw [ajtaiHash_sub, h, sub_self]⟩

/-- `(x, y)` is a collision of Ajtai's hash function for `A` in `[0, β]^m`: distinct inputs in
`[0, β]^m` with the same hash. -/
def IsAjtaiCollision (A : Matrix (Fin n) (Fin m) (ZMod q)) (β : ℕ) (x y : Fin m → ℤ) : Prop :=
  x ≠ y ∧ (∀ i, 0 ≤ x i ∧ x i ≤ β) ∧ (∀ i, 0 ≤ y i ∧ y i ≤ β) ∧
    ajtaiHash A x = ajtaiHash A y

instance (A : Matrix (Fin n) (Fin m) (ZMod q)) (β : ℕ) (x y : Fin m → ℤ) :
    Decidable (IsAjtaiCollision A β x y) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- A collision in `[0, β]^m` differs by a short integer solution with bound `β`. -/
theorem IsAjtaiCollision.isSolution_sub {A : Matrix (Fin n) (Fin m) (ZMod q)} {β : ℕ}
    {x y : Fin m → ℤ} (h : IsAjtaiCollision A β x y) : SIS.IsSolution A β (x - y) :=
  let ⟨hxy, hx, hy, hxy'⟩ := h
  ⟨sub_ne_zero.mpr hxy, fun i => by
    have hx' := hx i
    have hy' := hy i
    simp only [Pi.sub_apply, abs_le]
    omega,
    show ajtaiHash A (x - y) = 0 by rw [ajtaiHash_sub, hxy', sub_self]⟩

/-- The SIS solver built from a collision finder: run the finder and return the difference of
its pair. -/
def collisionToSIS (F : Matrix (Fin n) (Fin m) (ZMod q) → ProbComp ((Fin m → ℤ) × (Fin m → ℤ)))
    (A : Matrix (Fin n) (Fin m) (ZMod q)) : ProbComp (Fin m → ℤ) := do
  let (x, y) ← F A
  return x - y

section Experiment

variable (q) [NeZero q]

/-- The Ajtai collision-finding experiment for modulus `q`, dimensions `n × m` and box
`[0, β]^m`: the challenger draws a uniform `A ∈ ℤ_q^{n×m}`; the finder wins when it returns a
collision of `ajtaiHash A` in the box. -/
noncomputable def ajtaiCollisionExperiment (β : ℕ)
    (F : Matrix (Fin n) (Fin m) (ZMod q) → ProbComp ((Fin m → ℤ) × (Fin m → ℤ))) :
    ProbComp Bool := do
  let A ← ProbComp.uniform (Matrix (Fin n) (Fin m) (ZMod q))
  let (x, y) ← F A
  return decide (IsAjtaiCollision A β x y)

/-- Every typed collision finder's advantage is at most the SIS advantage of `collisionToSIS`, for
every nonzero modulus, dimension and bound. This is the concrete step of
[GoldreichGoldwasserHalevi1996], Theorem 2, for inputs in `[0, β]^m` instead of `{0,1}^m`: the
difference of a collision in `[0, β]^m` is a SIS solution with bound `β`. -/
theorem ajtaiAdvantage_le_sisAdvantage (β : ℕ)
    (F : Matrix (Fin n) (Fin m) (ZMod q) → ProbComp ((Fin m → ℤ) × (Fin m → ℤ))) :
    Game.succProbability (ProbComp.eval (ajtaiCollisionExperiment q β F)) ≤
      Game.succProbability (ProbComp.eval (sisExperiment q β (collisionToSIS F))) := by
  simp only [ajtaiCollisionExperiment, sisExperiment,
    collisionToSIS, bind_assoc, ProbComp.eval_bind]
  exact Game.succProbability_bind_mono_on_support _ fun A _ =>
    Game.succProbability_bind_mono_on_support _ fun ⟨x, y⟩ _ => by
      by_cases h : IsAjtaiCollision A β x y <;>
        simp [Game.succProbability, h, IsAjtaiCollision.isSolution_sub]

end Experiment

/-! ### Ajtai's hash family on words -/

/-- The word `s` read as a 0/1 integer vector of length `m`: coordinate `i` is bit `i` of
`BitString.ofList m s`, which pads short words with `false` and ignores bits beyond `m`. -/
def binaryVec (m : ℕ) (s : List Bool) : Fin m → ℤ :=
  fun i => ((BitString.ofList m s i).toNat : ℤ)

/-- Words of length `m` are determined by their 0/1 vectors. -/
theorem binaryVec_injOn {m : ℕ} {s₁ s₂ : List Bool} (h₁ : s₁.length = m) (h₂ : s₂.length = m)
    (h : binaryVec m s₁ = binaryVec m s₂) : s₁ = s₂ := by
  rw [← BitString.ofFn_ofList h₁, ← BitString.ofFn_ofList h₂]
  refine congrArg List.ofFn (funext fun i => ?_)
  have hi := congrFun h i
  simp only [binaryVec, Nat.cast_inj] at hi
  revert hi
  cases BitString.ofList m s₁ i <;> cases BitString.ofList m s₂ i <;> simp

/-- Two distinct words of length `m` with the same Ajtai hash form a collision in `[0, β]^m` for
every `β ≥ 1`. -/
private theorem isAjtaiCollision_binaryVec {A : Matrix (Fin n) (Fin m) (ZMod q)} {β : ℕ}
    (hβ : 1 ≤ β) {s₁ s₂ : List Bool} (h₁ : s₁.length = m) (h₂ : s₂.length = m) (hne : s₁ ≠ s₂)
    (h : ajtaiHash A (binaryVec m s₁) = ajtaiHash A (binaryVec m s₂)) :
    IsAjtaiCollision A β (binaryVec m s₁) (binaryVec m s₂) := by
  have hbox (s : List Bool) (i : Fin m) : 0 ≤ binaryVec m s i ∧ binaryVec m s i ≤ β := by
    cases hb : BitString.ofList m s i <;> simp [binaryVec, hb, (by exact_mod_cast hβ : (1 : ℤ) ≤ β)]
  exact ⟨fun hv => hne (binaryVec_injOn h₁ h₂ hv), hbox s₁, hbox s₂, h⟩

section Family

variable (P : SISParams)

/-- The key law of Ajtai's hash family at security parameter `κ`: a uniform matrix
`A ∈ ℤ_q^{n×m}`, for the dimensions and modulus that `P` assigns to `κ`, returned as the SIS
input `⟨κ, A⟩` ([GoldreichGoldwasserHalevi1996], Section 3, p. 4). -/
noncomputable def ajtaiSetup (κ : ℕ) : PMF P.Input :=
  (ProbComp.eval (ProbComp.uniform (Matrix (Fin (P.n κ)) (Fin (P.m κ)) (ZMod (P.q κ))))).map
    fun A => ⟨κ, A⟩

/-- Ajtai's hash family on words ([GoldreichGoldwasserHalevi1996], Section 3, p. 4). The key `d`
is a SIS input `⟨κ, A⟩`, and the word `s` hashes to `A s mod q`, where `s` is read as a 0/1
vector of length `m = P.m κ` (`binaryVec`). On the words of length `m`, the source's message space
`{0,1}^m`, this is the source's `h_A(s) = A s mod q`. -/
def ajtaiWordHash (d : P.Input) (s : List Bool) : Fin (P.n d.secParam) → ZMod (P.q d.secParam) :=
  ajtaiHash d.matrix (binaryVec (P.m d.secParam) s)

/-- The SIS solver built from a collision finder for `ajtaiWordHash`. It gives the finder `κ` and
the key `⟨κ, A⟩`, reads both returned words as 0/1 vectors, and returns their difference
(`collisionToSIS`). This is the reduction in the proof of [GoldreichGoldwasserHalevi1996],
Theorem 2 (p. 5). -/
def ajtaiWordCollisionToSIS (F : CollisionFinderFor P.Input) : P.Solver :=
  fun κ => collisionToSIS fun A =>
    (fun (s₁, s₂) => (binaryVec (P.m κ) s₁, binaryVec (P.m κ) s₂)) <$> F κ ⟨κ, A⟩

variable {P}

/-- At one security parameter `κ` with `P.β κ ≥ 1`, a collision finder's success probability
against `ajtaiWordHash` on the words of length `P.m κ` is at most the SIS advantage of
`ajtaiWordCollisionToSIS`. This is the concrete step of [GoldreichGoldwasserHalevi1996],
Theorem 2; it goes through the typed bound `ajtaiAdvantage_le_sisAdvantage`. -/
theorem succProbability_collisionGameFor_ajtaiWordHash_le (F : CollisionFinderFor P.Input)
    {κ : ℕ} (hβ : 1 ≤ P.β κ) :
    Game.succProbability (collisionGameFor (ajtaiSetup P) (ajtaiWordHash P)
        (fun _ d s => s.length == P.m d.secParam) F κ) ≤
      Game.succProbability
        (ProbComp.eval (sisExperiment (P.q κ) (P.β κ) (ajtaiWordCollisionToSIS P F κ))) := by
  refine le_trans ?_ (ajtaiAdvantage_le_sisAdvantage (P.q κ) (P.β κ) _)
  simp only [collisionGameFor, Game.withSetup, collisionExperiment, ajtaiSetup,
    ajtaiCollisionExperiment, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map,
    PMF.bind_map, Function.comp_def]
  refine Game.succProbability_bind_mono_on_support _ fun A _ =>
    Game.succProbability_bind_mono_on_support _ fun (s₁, s₂) _ => ?_
  by_cases hcol : isCollisionFor (ajtaiWordHash P) (fun _ d s => s.length == P.m d.secParam) κ
      ⟨κ, A⟩ s₁ s₂ = true
  · obtain ⟨h₁, h₂, hne, hH⟩ := isCollisionFor_eq_true_iff.mp hcol
    have hA := isAjtaiCollision_binaryVec hβ (beq_iff_eq.mp h₁) (beq_iff_eq.mp h₂) hne hH
    simp only [hcol, hA, decide_true, le_refl]
  · simp [Game.succProbability, Bool.eq_false_iff.mpr hcol]

/-- Subtracting the 0/1 vectors of two words and encoding the result as a SIS answer takes
polynomial time in the unary length and the two words. -/
private theorem computableInPolyTime_encodeVec_binaryVec_sub :
    ComputableInPolyTime (fun p : ℕ × List Bool × List Bool =>
        SIS.encodeVec (binaryVec p.1 p.2.1 - binaryVec p.1 p.2.2))
      (encProd encUnary (encProd encBits encBits)) encBits := by
  open ComputableInPolyTime in
  let encB2 := encProd encBits encBits
  let encP := encProd encUnary encB2
  have hboolZ : ComputableInPolyTime (fun b : Bool => (b.toNat : ℤ)) encBool encIntBin :=
    of_finite _
  have hb := (snd encUnary encB2).comp (fst encP encUnary)
  refine (mapWithInput
      (f := fun (p : ℕ × List Bool × List Bool) i =>
        ((p.2.1.getD i false).toNat : ℤ) - ((p.2.2.getD i false).toNat : ℤ))
      (unary_range' (fst encUnary encB2)) <| intBin_sub'
      (hboolZ.comp (bitsGetDWithInput ((fst encBits encBits).comp hb) (snd encP encUnary) false))
      (hboolZ.comp (bitsGetDWithInput ((snd encBits encBits).comp hb) (snd encP encUnary) false)))
    |>.encoding_comp.of_enc_eq fun ⟨m, s₁, s₂⟩ =>
    congrArg (encList encIntBin) (List.ext_getElem (by simp only [List.length_map,
      List.length_range, List.length_ofFn]) fun _ _ _ => by
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, Pi.sub_apply, binaryVec,
        BitString.ofList, List.getD_eq_getElem?_getD])

/-- `ajtaiWordCollisionToSIS` is a PPT SIS solver when the collision finder is uniform strict PPT
and `P.m` is computable in polynomial time. -/
theorem isPPT_ajtaiWordCollisionToSIS (hm : ComputableInPolyTime P.m encUnary encUnary)
    {F : CollisionFinderFor P.Input}
    (hF : IsPPTOn (encProd encUnary P.encInput) (encProd encBits encBits) fun p => F p.1 p.2) :
    (ajtaiWordCollisionToSIS P F).IsPPT := by
  open ComputableInPolyTime in
  have hsec := SISParams.computableInPolyTime_secParam (P := P)
  have hpost : ComputableInPolyTime
      (fun p : P.Input × List Bool × List Bool =>
        SIS.encodeVec (binaryVec (P.m p.1.secParam) p.2.1 - binaryVec (P.m p.1.secParam) p.2.2))
      (encProd P.encInput (encProd encBits encBits)) encBits :=
    computableInPolyTime_encodeVec_binaryVec_sub.comp
      ((hm.comp (hsec.comp (fst P.encInput (encProd encBits encBits)))).prod
        (snd P.encInput (encProd encBits encBits)))
  refine ((hF.preprocess (hsec.prod id')).map_with
      (f := fun x w =>
        SIS.encodeVec (binaryVec (P.m x.secParam) w.1 - binaryVec (P.m x.secParam) w.2))
      hpost).congr fun _ => ?_
  simp only [ajtaiWordCollisionToSIS, collisionToSIS, ProbComp.eval_map, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, PMF.bind_map, Function.comp_def]
  rfl

/-- **Ajtai's hash family is collision resistant under SIS** ([GoldreichGoldwasserHalevi1996],
Theorem 2, p. 4). Let `P` be a SIS parameter family whose column count `P.m` is computable in
polynomial time and whose bound `P.β` is at least `1`. If `SIS P` holds, then no uniform strict PPT
finder that is given `κ` and the key `⟨κ, A⟩`, for a uniform `A ∈ ℤ_q^{n×m}`, finds two distinct
words of length `m` with the same hash `A s mod q`, except with negligible probability. This is
collision resistance in the standard model, `CollisionResistantForOn` ([BonehShoup2023],
Definition 8.2 and Attack Game 8.1), with digests typed in `ℤ_q^n`.

The proof applies `SIS P` to `ajtaiWordCollisionToSIS`, which returns the difference
`s₁ - s₂ ∈ {-1, 0, 1}^m` of the colliding words as in the source's proof, through its
certificate `isPPT_ajtaiWordCollisionToSIS`.

This statement differs from the source in these ways.
* The source takes `n` as the security parameter and requires `n log q < m ≤ q / (2 n⁴)` and
  `q = O(n^c)` (Section 2.2, p. 3). Here the security parameter is `κ`, and `P` is any family with
  `P.m` computable in polynomial time and `P.β ≥ 1`. The reduction uses no relation between the
  parameters. The source needs them for its Theorem 1, which reduces worst-case lattice problems
  to Problem (A2), and for compression (Section 3.1, p. 5); this theorem claims neither.
* The assumption is `SIS P`, with `ℓ_∞` bound `P.β κ`. At `P.β = 1` it is the source's Problem
  (A2) (Section 2.3, p. 4), whose solutions are the nonzero `x ∈ {-1, 0, 1}^m` with `Mx ≡ 0`
  `(mod q)`. A larger bound makes the assumption stronger. With bound `0`, `SIS P` holds vacuously,
  which is why `P.β ≥ 1` is required.
* Theorem 2 is stated for (expected) running time `T(n, m, q)`. Here finders and SIS solvers are
  uniform strict PPT, and the conclusion is negligible success.
* The key law `ajtaiSetup P` is a distribution. Efficient sampling of `ajtaiSetup P` (exact for
  power-of-two moduli via `ajtaiSetupPowTwo`, and within negligible statistical distance for
  arbitrary positive binary moduli via `ajtaiSetupApprox` and
  `SIS.collisionResistantForOn_ajtaiWordHash_approxSetup`) and efficient domain/digest recognition
  and hash evaluation (`computableInPolyTime_ajtaiWordValid`,
  `computableInPolyTime_ajtaiDigestValid`, `computableInPolyTime_ajtaiWordHash`) are certified
  separately below, matching [BonehShoup2023], Definitions 2.9 and 8.2.
* `P.m` must be computable in polynomial time so that the reduction can write an answer of
  length `m` when the finder's words have the wrong length. -/
theorem SIS.collisionResistantForOn_ajtaiWordHash
    (hm : ComputableInPolyTime P.m encUnary encUnary) (hβ : ∀ κ, 1 ≤ P.β κ) (hSIS : SIS P) :
    CollisionResistantForOn P.encInput (ajtaiSetup P) (ajtaiWordHash P)
      (fun _ d s => s.length == P.m d.secParam) :=
  CollisionResistantForOn.of_negligible fun F hF =>
    negligible_of_le (hSIS _ (isPPT_ajtaiWordCollisionToSIS hm hF))
      fun κ => succProbability_collisionGameFor_ajtaiWordHash_le F (hβ κ)

/-! ### Efficiency certificate for typed `collisionToSIS` -/

/-- A typed Ajtai collision finder for the parameter family `P`: given the security parameter `κ`
and a public matrix `A ∈ ℤ_q^{n×m}`, it returns a candidate colliding pair of integer vectors in
`ℤ^m`. `AjtaiFinder.IsPPT` states its efficiency on encodings. -/
abbrev SISParams.AjtaiFinder (P : SISParams) : Type :=
  (κ : ℕ) → Matrix (Fin (P.n κ)) (Fin (P.m κ)) (ZMod (P.q κ)) →
    ProbComp ((Fin (P.m κ) → ℤ) × (Fin (P.m κ) → ℤ))

/-- A typed Ajtai collision finder is PPT when one uniform strict PPT machine reads `P.encInput`
and writes the pair of framed sign-magnitude integer-vector encodings
`(SIS.encodeVec p.1, SIS.encodeVec p.2)`. -/
def SISParams.AjtaiFinder.IsPPT {P : SISParams} (F : P.AjtaiFinder) : Prop :=
  IsPPTOn P.encInput (encProd encBits encBits) fun x =>
    (fun p => (SIS.encodeVec p.1, SIS.encodeVec p.2)) <$> F x.secParam x.matrix

/-- Decode two framed sign-magnitude integer lists, subtract them coordinatewise, and re-encode. -/
def subEncodedVecs (p : List Bool × List Bool) : List Bool :=
  encList encIntBin
    (((Decoder.list Decoder.intBin).decode p.1).zip
      ((Decoder.list Decoder.intBin).decode p.2) |>.map fun q => q.1 - q.2)

/-- `subEncodedVecs` computes `SIS.encodeVec (u - v)` from `(SIS.encodeVec u, SIS.encodeVec v)`. -/
theorem subEncodedVecs_encodeVec {m : ℕ} (u v : Fin m → ℤ) :
    subEncodedVecs (SIS.encodeVec u, SIS.encodeVec v) = SIS.encodeVec (u - v) := by
  simp only [subEncodedVecs, SIS.encodeVec, Decoder.decode_enc]
  refine congrArg (encList encIntBin) (List.ext_getElem (by simp) fun i h₁ _ => ?_)
  simp

/-- `subEncodedVecs` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_subEncodedVecs :
    ComputableInPolyTime subEncodedVecs (encProd encBits encBits) encBits := by
  open ComputableInPolyTime in
  have hdec := (Decoder.list Decoder.intBin).computableInPolyTime
  have hzip := (zip encIntBin encIntBin).comp ((hdec.comp (fst _ _)).prod (hdec.comp (snd _ _)))
  exact (mapWithInput hzip (intBin_sub.comp (snd _ _))).encoding_comp

/-- `collisionToSIS` is a uniform strict PPT SIS solver whenever the typed collision finder `F` is
uniform strict PPT, with no extra assumptions on `P`. -/
theorem isPPT_collisionToSIS {F : P.AjtaiFinder} (hF : F.IsPPT) :
    SISParams.Solver.IsPPT (fun κ => collisionToSIS (F κ)) := by
  refine (hF.map computableInPolyTime_subEncodedVecs).congr fun x => ?_
  simp only [collisionToSIS, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.map_comp, PMF.map_bind, PMF.pure_map]
  rw [PMF.map]
  refine congrArg ((F x.secParam x.matrix).eval.bind) (funext fun ⟨u, v⟩ => ?_)
  exact congrArg PMF.pure (subEncodedVecs_encodeVec u v)

/-- **Typed `[0, β]^m` collision resistance under SIS**: if `SIS P` holds, every uniform strict
PPT typed collision finder `F : P.AjtaiFinder` has negligible collision-finding advantage in
`ajtaiCollisionExperiment`. This is the typed `[0, β]^m` asymptotic corollary of
`ajtaiAdvantage_le_sisAdvantage` and `isPPT_collisionToSIS`; for the standard-model
`CollisionResistantForOn` theorem over `{0, 1}^m` ([GoldreichGoldwasserHalevi1996], Theorem 2),
see `SIS.collisionResistantForOn_ajtaiWordHash`. -/
theorem ajtaiAdvantage_negligible_of_sis (hSIS : SIS P) (F : P.AjtaiFinder) (hF : F.IsPPT) :
    Negligible fun κ =>
      Game.succProbability (ProbComp.eval (ajtaiCollisionExperiment (P.q κ) (P.β κ) (F κ))) :=
  negligible_of_le (hSIS (fun κ => collisionToSIS (F κ)) (isPPT_collisionToSIS hF))
    fun κ => ajtaiAdvantage_le_sisAdvantage (P.q κ) (P.β κ) (F κ)

/-! ### Hash-family efficiency certificates ([BonehShoup2023], Definition 8.2) -/

/-- Canonical framed binary encoding of a residue vector `y : Fin n → ZMod q`: the framed list of
each coordinate's canonical representative in `[0, q)` encoded with `encNat`. -/
def SIS.encodeResidueVec {n q : ℕ} (y : Fin n → ZMod q) : List Bool :=
  encList encNat (List.ofFn fun i => (y i).val)

/-- Residue vectors of fixed length over `ZMod q` are determined by their encodings when
`q ≠ 0`. -/
theorem SIS.encodeResidueVec_injective {n q : ℕ} [NeZero q] :
    Function.Injective (SIS.encodeResidueVec (n := n) (q := q)) := by
  intro u v h
  have hfn := List.ofFn_injective ((encList encNat).injective h)
  ext i
  exact ZMod.val_injective q (congrFun hfn i)

/-- Message-space validity predicate for Ajtai's word hash family: valid messages for key `d` are
bit strings of length `P.m d.secParam` (`{0, 1}^m`). -/
def ajtaiWordValid (P : SISParams) (d : P.Input) (s : List Bool) : Bool :=
  s.length == P.m d.secParam

/-- Message-space recognition for Ajtai's word hash family (`{0, 1}^m`, [BonehShoup2023],
Definition 8.2 item 1) is computable in polynomial time when `P.m` is unary polynomial-time. -/
theorem computableInPolyTime_ajtaiWordValid
    (hm : ComputableInPolyTime P.m encUnary encUnary) :
    ComputableInPolyTime (fun p : P.Input × List Bool => ajtaiWordValid P p.1 p.2)
      (encProd P.encInput encBits) encBool := by
  open ComputableInPolyTime in
  exact unary_beq (length_bits_comp (snd _ _))
    (hm.comp ((SISParams.computableInPolyTime_secParam (P := P)).comp (fst _ _)))

/-- Digest-space validity predicate for Ajtai's word hash family: accepts exactly the canonical
`SIS.encodeResidueVec` encodings of vectors in `ℤ_q^n` for key `d`. -/
def ajtaiDigestValid (P : SISParams) (d : P.Input) (w : List Bool) : Bool :=
  let residues := (Decoder.list Decoder.nat).decode w
  (encList encNat residues == w) && (residues.length == P.n d.secParam) &&
    residues.all fun r => decide (r < P.q d.secParam)

/-- `ajtaiDigestValid P d` recognizes exactly the canonical encodings of digests in `ℤ_q^n`. -/
theorem ajtaiDigestValid_eq_true_iff (d : P.Input) (w : List Bool) :
    ajtaiDigestValid P d w = true ↔
      ∃ y : Fin (P.n d.secParam) → ZMod (P.q d.secParam), SIS.encodeResidueVec y = w := by
  constructor
  · intro h
    simp only [ajtaiDigestValid, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
      decide_eq_true_eq] at h
    obtain ⟨⟨henc, hlen⟩, hlt⟩ := h
    set residues := (Decoder.list Decoder.nat).decode w
    refine ⟨fun i => (residues[i.val]'(i.isLt.trans_eq hlen.symm) : ZMod (P.q d.secParam)), ?_⟩
    rw [SIS.encodeResidueVec, ← henc]
    refine congrArg (encList encNat) (List.ext_getElem (by simp [hlen]) fun i hi _ => ?_)
    have hi' : i < residues.length := by simpa [hlen] using hi
    have hlti : residues[i]'hi' < P.q d.secParam := hlt _ (List.getElem_mem hi')
    simp only [List.getElem_ofFn, ZMod.val_natCast]
    exact Nat.mod_eq_of_lt hlti
  · rintro ⟨y, rfl⟩
    simp only [ajtaiDigestValid, SIS.encodeResidueVec, Decoder.decode_enc, beq_self_eq_true,
      List.length_ofFn, Bool.true_and, List.all_eq_true, List.mem_ofFn, decide_eq_true_eq,
      forall_exists_index, forall_apply_eq_imp_iff]
    intro i
    exact ZMod.val_lt (y i)

/-- Digest-space recognition for Ajtai's word hash family (`ℤ_q^n`, [BonehShoup2023],
Definition 8.2 item 1) is computable in polynomial time when `P.n` is unary polynomial-time and
`P.q` is binary polynomial-time. -/
theorem computableInPolyTime_ajtaiDigestValid
    (hn : ComputableInPolyTime P.n encUnary encUnary)
    (hq : ComputableInPolyTime P.q encUnary encNat) :
    ComputableInPolyTime (fun p : P.Input × List Bool => ajtaiDigestValid P p.1 p.2)
      (encProd P.encInput encBits) encBool := by
  open ComputableInPolyTime in
  let encIn := encProd P.encInput encBits
  have hsec := (SISParams.computableInPolyTime_secParam (P := P)).comp (fst P.encInput encBits)
  have hres : ComputableInPolyTime
      (fun p : P.Input × List Bool => (Decoder.list Decoder.nat).decode p.2)
      encIn (encList encNat) :=
    (Decoder.list Decoder.nat).computableInPolyTime.comp (snd P.encInput encBits)
  have hq' : ComputableInPolyTime (fun q : (P.Input × List Bool) × ℕ => P.q q.1.1.secParam)
      (encProd encIn encNat) encNat := (hq.comp hsec).comp (fst encIn encNat)
  exact bool_and'
    (bool_and' (beq (encB := encBits) hres.encoding_comp (snd P.encInput encBits))
      (unary_beq (length_list' hres) (hn.comp hsec)))
    (allWithInput (test := fun p r => decide (r < P.q p.1.secParam)) hres
      (binary_lt' (snd encIn encNat) hq'))

/-- Read the row-major residue lists of `x.matrix` directly from `P.encInput x`. -/
private theorem computableInPolyTime_matrixRows :
    ComputableInPolyTime
      (fun x : P.Input => List.ofFn fun i => List.ofFn fun j => (x.matrix i j).val)
      P.encInput (encList (encList encNat)) :=
  (ComputableInPolyTime.snd encUnary (encList (encList encNat))).comp
    (ComputableInPolyTime.of_eq
      (f := fun x : P.Input =>
        (x.secParam, List.ofFn fun i => List.ofFn fun j => (x.matrix i j).val))
      fun _ => rfl)

/-- Evaluate `A s mod q` on a row-major residue matrix `rows` and bit string `s`. -/
private def evalAjtaiWordRows (q : ℕ) (rows : List (List ℕ)) (s : List Bool) : List ℕ :=
  rows.map fun row => (row.zipIdx.map fun x => if s.getD x.2 false then x.1 else 0).sum % q

private theorem evalAjtaiWordRows_ofFn (d : P.Input) (s : List Bool) :
    evalAjtaiWordRows (P.q d.secParam)
        (List.ofFn fun i => List.ofFn fun j => (d.matrix i j).val) s =
      List.ofFn fun i => (ajtaiWordHash P d s i).val := by
  refine List.ext_getElem (by simp [evalAjtaiWordRows]) fun i hi _ => ?_
  have hin : i < P.n d.secParam := by simpa [evalAjtaiWordRows] using hi
  have hzip :
      ((List.ofFn fun j => (d.matrix ⟨i, hin⟩ j).val).zipIdx.map
          fun x => if s.getD x.2 false then x.1 else 0) =
        List.ofFn fun j : Fin (P.m d.secParam) =>
          if s.getD j.val false then (d.matrix ⟨i, hin⟩ j).val else 0 := by
    refine List.ext_getElem (by simp) fun j hj _ => ?_
    simp
  simp only [evalAjtaiWordRows, List.getElem_map, List.getElem_ofFn, hzip, List.sum_ofFn,
    ← ZMod.val_natCast, Nat.cast_sum, ajtaiWordHash, ajtaiHash, Matrix.mulVec, dotProduct]
  refine congrArg ZMod.val (Finset.sum_congr rfl fun j _ => ?_)
  cases hb : s[j.val]?.getD false <;>
    simp [binaryVec, BitString.ofList, List.getD_eq_getElem?_getD, hb]

/-- Evaluating Ajtai's word hash `ajtaiWordHash P d s` and encoding its digest with
`SIS.encodeResidueVec` ([BonehShoup2023], Definition 8.2 item 2) is computable in deterministic
polynomial time when `P.q` is binary polynomial-time. Neither `P.n` nor `P.m` needs a separate
certificate because the row-major matrix encoding in `P.encInput` already exposes both
dimensions. -/
theorem computableInPolyTime_ajtaiWordHash
    (hq : ComputableInPolyTime P.q encUnary encNat) :
    ComputableInPolyTime
      (fun p : P.Input × List Bool => SIS.encodeResidueVec (ajtaiWordHash P p.1 p.2))
      (encProd P.encInput encBits) encBits := by
  open ComputableInPolyTime in
  let encIn := encProd P.encInput encBits
  let encRow := encProd encIn (encList encNat)
  let encPair := encProd encNat encUnary
  exact (mapWithInput
    (f := fun (p : P.Input × List Bool) (row : List ℕ) =>
      (row.zipIdx.map fun x => if p.2.getD x.2 false then x.1 else 0).sum % P.q p.1.secParam)
    ((computableInPolyTime_matrixRows (P := P)).comp (fst P.encInput encBits))
    (binary_mod' (binary_sum.comp (mapWithInput
      (f := fun (q : (P.Input × List Bool) × List ℕ) (x : ℕ × ℕ) =>
        if q.1.2.getD x.2 false then x.1 else 0)
      ((zipIdx encNat).comp (snd encIn (encList encNat)))
      (ite (bitsGetDWithInput
            (((snd P.encInput encBits).comp (fst encIn (encList encNat))).comp (fst encRow encPair))
          ((snd encNat encUnary).comp (snd encRow encPair)) false)
        ((fst encNat encUnary).comp (snd encRow encPair)) (const 0))))
      (hq.comp ((SISParams.computableInPolyTime_secParam (P := P)).comp
        ((fst P.encInput encBits).comp (fst encIn (encList encNat))))))).encoding_comp.of_enc_eq
    fun ⟨d, s⟩ => congrArg (encList encNat) (evalAjtaiWordRows_ofFn d s).symm

/-- Testing whether `(s₁, s₂)` is a valid collision for `ajtaiWordHash P` under key `d` is
computable in polynomial time when `P.m` is unary polynomial-time and `P.q` is binary
polynomial-time. -/
theorem computableInPolyTime_isCollisionFor_ajtaiWordHash
    (hm : ComputableInPolyTime P.m encUnary encUnary)
    (hq : ComputableInPolyTime P.q encUnary encNat) :
    ComputableInPolyTime
      (fun p : ℕ × P.Input × List Bool × List Bool =>
        isCollisionFor (ajtaiWordHash P) (fun _ d s => s.length == P.m d.secParam)
          p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encProd encUnary (encProd P.encInput (encProd encBits encBits))) encBool := by
  open ComputableInPolyTime in
  let encB2 := encProd encBits encBits
  let encIB2 := encProd P.encInput encB2
  have hd := (fst P.encInput encB2).comp (snd encUnary encIB2)
  have hs1 := (fst encBits encBits).comp ((snd P.encInput encB2).comp (snd encUnary encIB2))
  have hs2 := (snd encBits encBits).comp ((snd P.encInput encB2).comp (snd encUnary encIB2))
  have hval := computableInPolyTime_ajtaiWordValid hm
  have hhash := computableInPolyTime_ajtaiWordHash hq
  refine (bool_and' (bool_and'
      (bool_and' (hval.comp (hd.prod hs1)) (hval.comp (hd.prod hs2))) (bne hs1 hs2))
    (beq (encB := encBits) (hhash.comp (hd.prod hs1)) (hhash.comp (hd.prod hs2)))).of_enc_eq
    fun ⟨κ, d, s₁, s₂⟩ => congrArg encBool ?_
  simp only [isCollisionFor, ajtaiWordValid]
  congr 1
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  exact (SIS.encodeResidueVec_injective (n := P.n d.secParam) (q := P.q d.secParam)).eq_iff.symm

/-- At any given key `d`, running `collisionExperiment` for `ajtaiWordHash P` against a uniform
strict PPT finder is itself uniform strict PPT when `P.m` is unary polynomial-time and `P.q` is
binary polynomial-time. -/
theorem isPPTOn_collisionExperiment_ajtaiWordHash
    (hm : ComputableInPolyTime P.m encUnary encUnary)
    (hq : ComputableInPolyTime P.q encUnary encNat)
    {F : CollisionFinderFor P.Input}
    (hF : IsPPTOn (encProd encUnary P.encInput) (encProd encBits encBits) fun p => F p.1 p.2) :
    IsPPTOn (encProd encUnary P.encInput) encBool fun p =>
      collisionExperiment (ajtaiWordHash P)
        (fun _ d s => s.length == P.m d.secParam) F p.1 p.2 := by
  open ComputableInPolyTime in
  let encB2 := encProd encBits encBits
  let encKI := encProd encUnary P.encInput
  exact hF.bind_with ((computableInPolyTime_isCollisionFor_ajtaiWordHash hm hq).comp <|
    ((fst encUnary P.encInput).comp (fst encKI encB2)).prod
      (((snd encUnary P.encInput).comp (fst encKI encB2)).prod (snd encKI encB2))).isPPTOn

end Family

end Cslib.Crypto

end

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped _root_.Matrix NNReal ENNReal

/-! ### Exact and approximate strict-PPT key generation for `ajtaiSetup` -/

section SetupSampling

variable (P : SISParams)

/-- Reconstruct a SIS input `⟨κ, A⟩` from a row-major list of entry residues. -/
private def inputOfRows (κ : ℕ) (rows : List (List ℕ)) : P.Input :=
  ⟨κ, Matrix.of fun i j => ((rows.getD i.val []).getD j.val 0 : ZMod (P.q κ))⟩

private theorem inputOfRows_ofFn (κ : ℕ) (A : Matrix (Fin (P.n κ)) (Fin (P.m κ)) (ZMod (P.q κ))) :
    inputOfRows P κ (List.ofFn fun i => List.ofFn fun j => (A i j).val) = ⟨κ, A⟩ := by
  simp only [inputOfRows, SISParams.Input.mk.injEq, heq_eq_eq, true_and]
  ext i j
  simp only [Matrix.of_apply, List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, j.isLt,
    dite_true, Option.getD_some, ZMod.natCast_zmod_val]

private theorem eval_replicate_replicate_sampleBinaryNat_eq {n m q w : ℕ} [NeZero q]
    (hq : q = 2 ^ w) :
    ProbComp.eval (OracleComp.replicate n (OracleComp.replicate m (ProbComp.sampleBinaryNat w))) =
      (PMF.uniformOfFintype (Matrix (Fin n) (Fin m) (ZMod q))).map
        fun A => List.ofFn fun i => List.ofFn fun j => (A i j).val := by
  subst hq
  exact ProbComp.eval_replicate_replicate_sampleBinaryNat n m w

private theorem eval_replicate_replicate_sampleModNat (n m width q : ℕ) [NeZero q] :
    ProbComp.eval
        (OracleComp.replicate n (OracleComp.replicate m (ProbComp.sampleModNat width q))) =
      (PMF.pi fun _ : Fin n => PMF.pi fun _ : Fin m =>
        (ProbComp.eval (ProbComp.sampleModNat width q)).map (Nat.cast : ℕ → ZMod q)).map
          fun A => List.ofFn fun i => List.ofFn fun j => (A i j).val := by
  simpa only [ProbComp.eval_replicateFin, ProbComp.eval_map] using
    ProbComp.eval_replicateFin_map
      (ProbComp.eval_replicateFin_map (ProbComp.eval_sampleModNat_eq_map_val width q) m) n

/-- Exact strict-PPT key generator for `ajtaiSetup P` when every modulus is a power of two
`P.q κ = 2 ^ w κ`: draws `P.n κ × P.m κ` independent `w κ`-bit unsigned integers and wraps them
into `P.Input`. -/
noncomputable def ajtaiSetupPowTwo (w : ℕ → ℕ) (_hq : ∀ κ, P.q κ = 2 ^ w κ) (κ : ℕ) :
    ProbComp P.Input :=
  inputOfRows P κ <$>
    OracleComp.replicate (P.n κ) (OracleComp.replicate (P.m κ) (ProbComp.sampleBinaryNat (w κ)))

/-- Approximate strict-PPT key generator for `ajtaiSetup P` at arbitrary positive binary moduli:
draws `P.n κ × P.m κ` independent bounded modular samples using `(P.q κ).size + precision κ` fair
bits per entry and wraps them into `P.Input`. -/
noncomputable def ajtaiSetupApprox (precision : ℕ → ℕ) (κ : ℕ) : ProbComp P.Input :=
  inputOfRows P κ <$>
    OracleComp.replicate (P.n κ)
      (OracleComp.replicate (P.m κ) (ProbComp.sampleModNat ((P.q κ).size + precision κ) (P.q κ)))

variable {P}

/-- For power-of-two moduli `P.q κ = 2 ^ w κ`, `ajtaiSetupPowTwo` samples `ajtaiSetup P κ`
exactly. -/
theorem eval_ajtaiSetupPowTwo {w : ℕ → ℕ} (hq : ∀ κ, P.q κ = 2 ^ w κ) (κ : ℕ) :
    ProbComp.eval (ajtaiSetupPowTwo P w hq κ) = ajtaiSetup P κ := by
  rw [ajtaiSetupPowTwo, ajtaiSetup, ProbComp.eval_map,
    eval_replicate_replicate_sampleBinaryNat_eq (hq κ), PMF.map_comp, ProbComp.eval_uniform]
  congr 1 with A : 1
  exact inputOfRows_ofFn P κ A

/-- `ajtaiSetupPowTwo` is a uniform strict PPT key generator when `P.n`, `P.m`, and the bit width
`w` are unary polynomial-time. -/
theorem isPPTOn_ajtaiSetupPowTwo {w : ℕ → ℕ} (hq : ∀ κ, P.q κ = 2 ^ w κ)
    (hn : ComputableInPolyTime P.n encUnary encUnary)
    (hm : ComputableInPolyTime P.m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary) :
    IsPPTOn encUnary P.encInput (ajtaiSetupPowTwo P w hq) := by
  rw [isPPTOn_iff_encoded]
  refine ((((isPPTOn_sampleBinaryNat.preprocess hw).replicate hm).replicate hn).map_with
      (f := fun κ rows => delimit (encUnary κ) ++ encList (encList encNat) rows)
      (ComputableInPolyTime.of_eq fun _ => rfl)).congr fun κ => ?_
  rw [ajtaiSetupPowTwo, ProbComp.eval_map, ProbComp.eval_map, ProbComp.eval_map,
    eval_replicate_replicate_sampleBinaryNat_eq (hq κ), PMF.map_comp, PMF.map_comp, PMF.map_comp]
  congr 1 with A : 1
  simp only [Function.comp_apply, SISParams.encInput_apply, SIS.encodeMatrix]
  rw [inputOfRows_ofFn P κ A]

/-- For power-of-two moduli `P.q κ = 2 ^ w κ`, the full Ajtai collision game (exact key sampling
followed by `collisionExperiment`) is uniform strict PPT whenever `P.n`, `P.m`, and `w` are unary
polynomial-time and the finder is uniform strict PPT. -/
theorem isPPTOn_collisionGame_ajtaiWordHash_powTwo {w : ℕ → ℕ} (hq : ∀ κ, P.q κ = 2 ^ w κ)
    (hn : ComputableInPolyTime P.n encUnary encUnary)
    (hm : ComputableInPolyTime P.m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    {F : CollisionFinderFor P.Input}
    (hF : IsPPTOn (encProd encUnary P.encInput) (encProd encBits encBits) fun p => F p.1 p.2) :
    IsPPTOn encUnary encBool (fun κ => do
      let d ← ajtaiSetupPowTwo P w hq κ
      collisionExperiment (ajtaiWordHash P)
        (fun _ d s => s.length == P.m d.secParam) F κ d) :=
  (isPPTOn_ajtaiSetupPowTwo hq hn hm hw).bind_with <|
    isPPTOn_collisionExperiment_ajtaiWordHash hm
      ((ComputableInPolyTime.binary_two_pow.comp hw).of_enc_eq fun κ => congrArg encNat (hq κ)) hF

private theorem eval_ajtaiSetupApprox (precision : ℕ → ℕ) (κ : ℕ) :
    ProbComp.eval (ajtaiSetupApprox P precision κ) =
      (PMF.pi fun _ : Fin (P.n κ) => PMF.pi fun _ : Fin (P.m κ) =>
        (ProbComp.eval (ProbComp.sampleModNat ((P.q κ).size + precision κ) (P.q κ))).map
          (Nat.cast : ℕ → ZMod (P.q κ))).map
        fun A => (⟨κ, A⟩ : P.Input) := by
  rw [ajtaiSetupApprox, ProbComp.eval_map, eval_replicate_replicate_sampleModNat, PMF.map_comp]
  congr 1 with A : 1
  exact inputOfRows_ofFn P κ A

/-- For arbitrary positive binary moduli `P.q`, `ajtaiSetupApprox P precision κ` is within
`CloseTo` statistical distance `P.n κ * P.m κ / 2 ^ precision κ` of the exact uniform key law
`ajtaiSetup P κ`. -/
theorem closeTo_ajtaiSetup_ajtaiSetupApprox (precision : ℕ → ℕ) (κ : ℕ) :
    CloseTo (ajtaiSetup P κ) (ProbComp.eval (ajtaiSetupApprox P precision κ))
      ((P.n κ : ℝ≥0∞) * P.m κ / 2 ^ precision κ) := by
  rw [ajtaiSetup, ProbComp.eval_uniform, eval_ajtaiSetupApprox]
  have h :=
    ((closeTo_uniform_sampleModNat ((P.q κ).size + precision κ) (P.q κ)).iid (P.m κ)).iid (P.n κ)
  simp only [PMF.iid_eq_pi, PMF.pi_uniformOfFintype] at h
  refine (h.map fun A => (⟨κ, A⟩ : P.Input)).mono ?_
  have hqle : (P.q κ : ℝ≥0∞) ≤ 2 ^ (P.q κ).size := by
    exact_mod_cast (Nat.lt_size_self (P.q κ)).le
  calc
    (P.n κ : ℝ≥0∞) * ((P.m κ : ℝ≥0∞) * ((P.q κ : ℝ≥0∞) / 2 ^ ((P.q κ).size + precision κ)))
        = (P.n κ : ℝ≥0∞) * P.m κ * P.q κ / 2 ^ ((P.q κ).size + precision κ) := by
          simp only [mul_div_assoc, mul_assoc]
    _ ≤ (P.n κ : ℝ≥0∞) * P.m κ * 2 ^ (P.q κ).size / 2 ^ ((P.q κ).size + precision κ) := by
          gcongr
    _ = (P.n κ : ℝ≥0∞) * P.m κ / 2 ^ precision κ := by
          rw [pow_add, mul_comm (2 ^ (P.q κ).size), ENNReal.mul_div_mul_right]
          · exact pow_ne_zero _ two_ne_zero
          · exact ENNReal.pow_ne_top ENNReal.ofNat_ne_top

/-- `ajtaiSetupApprox` is a uniform strict PPT key generator for arbitrary positive binary moduli
when `P.n`, `P.m`, and `precision` are unary polynomial-time and `P.q` is binary
polynomial-time. -/
theorem isPPTOn_ajtaiSetupApprox {precision : ℕ → ℕ}
    (hn : ComputableInPolyTime P.n encUnary encUnary)
    (hm : ComputableInPolyTime P.m encUnary encUnary)
    (hq : ComputableInPolyTime P.q encUnary encNat)
    (hprec : ComputableInPolyTime precision encUnary encUnary) :
    IsPPTOn encUnary P.encInput (ajtaiSetupApprox P precision) := by
  rw [isPPTOn_iff_encoded]
  refine ((((isPPTOn_sampleModNat
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.binary_size.comp hq) hprec) hq
    ).replicate hm).replicate hn).map_with
      (f := fun κ rows => delimit (encUnary κ) ++ encList (encList encNat) rows)
      (ComputableInPolyTime.of_eq fun _ => rfl)).congr fun κ => ?_
  rw [ajtaiSetupApprox, ProbComp.eval_map, ProbComp.eval_map, ProbComp.eval_map,
    Function.comp_apply, eval_replicate_replicate_sampleModNat, PMF.map_comp, PMF.map_comp,
    PMF.map_comp]
  congr 1 with A : 1
  simp only [Function.comp_apply, SISParams.encInput_apply, SIS.encodeMatrix]
  rw [inputOfRows_ofFn P κ A]

/-- For arbitrary positive binary moduli `P.q`, the full Ajtai collision game under
`ajtaiSetupApprox` is uniform strict PPT whenever `P.n`, `P.m`, `precision` are unary
polynomial-time, `P.q` is binary polynomial-time, and the finder is uniform strict PPT. -/
theorem isPPTOn_collisionGame_ajtaiWordHash_approx {precision : ℕ → ℕ}
    (hn : ComputableInPolyTime P.n encUnary encUnary)
    (hm : ComputableInPolyTime P.m encUnary encUnary)
    (hq : ComputableInPolyTime P.q encUnary encNat)
    (hprec : ComputableInPolyTime precision encUnary encUnary)
    {F : CollisionFinderFor P.Input}
    (hF : IsPPTOn (encProd encUnary P.encInput) (encProd encBits encBits) fun p => F p.1 p.2) :
    IsPPTOn encUnary encBool (fun κ => do
      let d ← ajtaiSetupApprox P precision κ
      collisionExperiment (ajtaiWordHash P)
        (fun _ d s => s.length == P.m d.secParam) F κ d) :=
  (isPPTOn_ajtaiSetupApprox hn hm hq hprec).bind_with
    (isPPTOn_collisionExperiment_ajtaiWordHash hm hq hF)

/-- **Ajtai's hash family remains collision resistant under its approximate strict-PPT key
generator** for arbitrary positive binary moduli `P.q`. Drawing each matrix entry via
`ajtaiSetupApprox P id` (using `(P.q κ).size + κ` fair bits per entry) shifts any finder's
collision probability by at most `(P.n κ * P.m κ) / 2 ^ κ`, which is negligible whenever `P.n` is
polynomially bounded and `P.m` is unary polynomial-time. Combined with `isPPTOn_ajtaiSetupApprox`,
`computableInPolyTime_ajtaiWordValid`, `computableInPolyTime_ajtaiDigestValid`, and
`computableInPolyTime_ajtaiWordHash`, this equips Ajtai's hash family with a strict-PPT key
generator, domain/digest recognition, and evaluation matching [BonehShoup2023], Definitions 2.9
and 8.2. -/
theorem SIS.collisionResistantForOn_ajtaiWordHash_approxSetup
    (hn : PolynomiallyBounded P.n)
    (hm : ComputableInPolyTime P.m encUnary encUnary)
    (hβ : ∀ κ, 1 ≤ P.β κ) (hSIS : SIS P) :
    CollisionResistantForOn P.encInput (fun κ => ProbComp.eval (ajtaiSetupApprox P id κ))
      (ajtaiWordHash P) (fun _ d s => s.length == P.m d.secParam) := by
  refine CollisionResistantForOn.of_negligible fun F hF =>
    negligible_of_le (((hSIS.collisionResistantForOn_ajtaiWordHash hm hβ).negligible F hF).add
      (hn.mul hm.polynomiallyBounded).negligible_div_two_pow) fun κ => ?_
  have hclose : CloseTo (ajtaiSetup P κ) (ProbComp.eval (ajtaiSetupApprox P id κ))
      ((((P.n κ * P.m κ : ℕ) : ℝ≥0) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) := by
    convert closeTo_ajtaiSetup_ajtaiSetupApprox id κ using 1
    rw [ENNReal.coe_div (pow_ne_zero _ two_ne_zero), ENNReal.coe_natCast, ENNReal.coe_pow,
      ENNReal.coe_ofNat, Nat.cast_mul, id_eq]
  exact Game.succProbability_le_add_of_advantage_le <|
    (Game.advantage_comm _ _).trans_le (Game.advantage_bind_le_of_closeTo hclose _)

end SetupSampling

end Cslib.Crypto
