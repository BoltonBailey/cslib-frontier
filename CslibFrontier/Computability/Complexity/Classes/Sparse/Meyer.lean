/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.NP.Advice
public import CslibFrontier.Computability.Complexity.Classes.Sparse.Turing
public import CslibFrontier.Computability.Complexity.Classes.Tally
import CslibFrontier.Computability.Circuit.Boolean.Advice
import CslibFrontier.Computability.Complexity.Classes.Oracle.ListOracle
import CslibFrontier.Computability.Complexity.Reduction.Turing
import CslibFrontier.Foundations.Data.List.TakeQuantifiers
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Cslib.Foundations.Data.Polynomial.Monotone

/-!
# `P/poly = P^SPARSE = P^TALLY` and `NP/poly = NP^SPARSE = NP^TALLY`

A problem has circuits of polynomial size exactly when it is decided in polynomial time relative to
some sparse oracle language, and then a tally oracle language suffices
(`Cslib.Complexity.PPolyOn_eq_iUnion_PWithOracle_SPARSE`,
`Cslib.Complexity.PPolyOn_eq_iUnion_PWithOracle_TALLY`).
[Hemaspaandra and Ogihara, p. 22][HemaspaandraOgihara2002] cite `P/poly = P^SPARSE` as well known,
and their bibliographic notes (p. 27) attribute it, through
[Berman and Hartmanis][BermanHartmanis1977], to Meyer. The same characterization holds for
nondeterministic polynomial time with advice: `NP/poly = NP^SPARSE = NP^TALLY`
(`Cslib.Complexity.NPPoly_eq_iUnion_NPWithOracle_SPARSE`,
`Cslib.Complexity.NPPoly_eq_iUnion_NPWithOracle_TALLY`).

The inclusion `P^S ⊆ P/poly` for sparse `S` is `Cslib.Complexity.PWithOracle_subset_PPolyOn`
(`CslibFrontier/Computability/Complexity/Classes/Sparse/Turing.lean`). This module proves the
converse, together with both directions for `NP/poly`. A problem in `P/poly` is decided in
polynomial time from advice strings `α n` of polynomial length that list its circuits
(`Cslib.Circuits.Boolean.PPoly.exists_evalAdvice`). The tally language `adviceTally α` holds the
unary word of `Nat.pair n i` exactly when bit `i` of `α n` is `true`
(`Cslib.Complexity.encUnary_pair_mem_adviceTally`). On an input of length `n` the reduction asks
the `|α n|` words for `(n, i)`, `i < |α n|`, reads `α n` off the answers, and evaluates the
circuits it lists. The requests are computed without the answers, so this is a polynomial-time
truth-table reduction to a tally language
(`Cslib.Complexity.exists_polyTimeTruthTableReducible_adviceTally`), and truth-table reductions are
Turing reductions (`Cslib.Complexity.PolyTimeTruthTableReducible.polyTimeTuringReducible`). Hence
`P/poly` is also the class of problems with polynomial-time truth-table reductions to tally
languages (`Cslib.Complexity.mem_PPolyOn_iff_exists_mem_TALLY_polyTimeTruthTableReducible`).

For `NP/poly`, replacing a sparse oracle `S` by its list of short members
(`Cslib.Complexity.ComputableInPolyTimeWithOracle.exists_listOracle_bool`) gives
`NP^S ⊆ NP/poly` (`Cslib.Complexity.NPWithOracle_subset_NPPoly`). Conversely, padding framed
advice `delimit (adv n)` to exact polynomial length and storing its bits in `adviceTally` lets a
polynomial-time oracle verifier recover `adv |enc a|` via
`Cslib.Complexity.computableInPolyTimeWithOracle_truthTableAnswers` and run the `NP/poly` verifier,
giving `NP/poly ⊆ NP^TALLY` (`Cslib.Complexity.exists_mem_TALLY_mem_NPWithOracle_of_mem_NPPoly`).

## Main definitions

* `Cslib.Complexity.adviceTally`: the tally language encoding the bits of an advice function.

## Main results

* `Cslib.Complexity.encUnary_pair_mem_adviceTally`, `Cslib.Complexity.adviceTally_mem_TALLY`:
  membership in `adviceTally α` reads the bits of `α`, and `adviceTally α` is tally.
* `Cslib.Complexity.exists_polyTimeTruthTableReducible_adviceTally`: a problem in `P/poly` has a
  polynomial-time truth-table reduction to `adviceTally α` for advice `α` of polynomial length.
* `Cslib.Complexity.exists_mem_TALLY_polyTimeTruthTableReducible_of_mem_PPolyOn`: a problem in
  `P/poly` is truth-table reducible in polynomial time to a tally language.
* `Cslib.Complexity.mem_PPolyOn_iff_exists_mem_TALLY_polyTimeTruthTableReducible`: `P/poly` is the
  class of problems truth-table reducible in polynomial time to tally languages.
* `Cslib.Complexity.exists_mem_TALLY_mem_PWithOracle_of_mem_PPolyOn`: `P/poly ⊆ P^TALLY`.
* `Cslib.Complexity.mem_PPolyOn_iff_exists_mem_SPARSE_mem_PWithOracle`,
  `Cslib.Complexity.mem_PPolyOn_iff_exists_mem_TALLY_mem_PWithOracle`: membership in `P/poly` is
  membership in `P^S` for a sparse, or tally, `S`.
* `Cslib.Complexity.PPolyOn_eq_iUnion_PWithOracle_SPARSE`,
  `Cslib.Complexity.PPolyOn_eq_iUnion_PWithOracle_TALLY`: `P/poly = P^SPARSE = P^TALLY`.
* `Cslib.Complexity.PolyTimeTruthTableReducible.mem_PPolyOn`: `P/poly` is closed downward under
  polynomial-time truth-table reductions.
* `Cslib.Complexity.NPWithOracle_subset_NPPoly`: `NP^S ⊆ NP/poly` for sparse `S`.
* `Cslib.Complexity.exists_mem_TALLY_mem_NPWithOracle_of_mem_NPPoly`: `NP/poly ⊆ NP^TALLY`.
* `Cslib.Complexity.mem_NPPoly_iff_exists_mem_TALLY_mem_NPWithOracle`,
  `Cslib.Complexity.mem_NPPoly_iff_exists_mem_SPARSE_mem_NPWithOracle`: membership in `NP/poly` is
  membership in `NP^S` for a tally, or sparse, `S`.
* `Cslib.Complexity.NPPoly_eq_iUnion_NPWithOracle_SPARSE`,
  `Cslib.Complexity.NPPoly_eq_iUnion_NPWithOracle_TALLY`: `NP/poly = NP^SPARSE = NP^TALLY`.

## References

* [L. A. Hemaspaandra, M. Ogihara, *The Complexity Theory Companion*][HemaspaandraOgihara2002]
* [L. Berman, J. Hartmanis, *On isomorphisms and density of NP and other complete
  sets*][BermanHartmanis1977]
-/

public section

namespace Cslib.Complexity

open Circuits Circuits.Boolean Turing.MultiTapeTM ComputableInPolyTime

variable {α : Type} {enc : α ↪ List Bool} {A : Set α}

/-- The tally language encoding the bits of the advice function `adv`: the unary word of
`Nat.pair n i` is a member exactly when bit `i` of `adv n` is `true`. Bits past the end of
`adv n` count as `false`. -/
def adviceTally (adv : ℕ → List Bool) : Set (List Bool) :=
  encUnary '' {k | (adv k.unpair.1).getD k.unpair.2 false = true}

/-- The unary word of `Nat.pair n i` lies in `adviceTally adv` exactly when bit `i` of `adv n` is
`true`. -/
theorem encUnary_pair_mem_adviceTally {adv : ℕ → List Bool} {n i : ℕ} :
    encUnary (Nat.pair n i) ∈ adviceTally adv ↔ (adv n).getD i false = true := by
  rw [adviceTally, encUnary.injective.mem_set_image, Set.mem_ofPred_eq, Nat.unpair_pair]

/-- `adviceTally adv` is a tally language. -/
theorem adviceTally_mem_TALLY (adv : ℕ → List Bool) : adviceTally adv ∈ TALLY :=
  image_encUnary_mem_TALLY _

/-- **Advice as a tally oracle.** A problem in `P/poly` has a polynomial-time truth-table
reduction to the tally language `adviceTally adv`, for some advice `adv` of polynomial length. On
an instance `a` with `n = |enc a|` the reduction asks the unary words of `Nat.pair n i` for
`i < |adv n|`, whose answers are the bits of `adv n`, and evaluates the circuits that `adv n`
lists on `enc a`. -/
theorem exists_polyTimeTruthTableReducible_adviceTally (hA : A ∈ PPolyOn enc) :
    ∃ adv : ℕ → List Bool, PolynomiallyBounded (fun n => (adv n).length) ∧
      PolyTimeTruthTableReducible enc encBits A (adviceTally adv) := by
  obtain ⟨L, hL, hAL⟩ := hA
  obtain ⟨S, W, P, adv, hlen, hadv, heval⟩ := PPoly.exists_evalAdvice hL Polynomial.X
  refine ⟨adv, hadv, fun a => P.eval (enc a).length,
    fun p => encUnary (Nat.pair (enc p.1).length p.2),
    fun p => evalAdvice (S.eval (enc p.1).length) (W.eval (enc p.1).length) p.2 (enc p.1),
    ⟨by polytime, by polytime, by polytime⟩,
    fun a => ?_⟩
  have hans : truthTableAnswers
      ((fun p : α × ℕ => encUnary (Nat.pair (enc p.1).length p.2)) ⁻¹' adviceTally adv)
      (fun a => P.eval (enc a).length) a = adv (enc a).length := by
    refine List.ext_getElem (by rw [length_truthTableAnswers, hlen]) fun i _ hi => ?_
    simp only [truthTableAnswers, List.getElem_ofFn, Set.mem_preimage,
      encUnary_pair_mem_adviceTally, List.getD_eq_getElem _ _ hi, Bool.decide_eq_true]
  rw [hans, heval _ _ (by simp), hAL a]

/-- **`P/poly ⊆ R_tt(TALLY)`**: a problem in `P/poly` has a polynomial-time truth-table reduction
to a tally language. -/
theorem exists_mem_TALLY_polyTimeTruthTableReducible_of_mem_PPolyOn (hA : A ∈ PPolyOn enc) :
    ∃ T ∈ TALLY, PolyTimeTruthTableReducible enc encBits A T := by
  obtain ⟨adv, -, h⟩ := exists_polyTimeTruthTableReducible_adviceTally hA
  exact ⟨adviceTally adv, adviceTally_mem_TALLY adv, h⟩

/-- **`P/poly ⊆ P^TALLY`**: a problem in `P/poly` is decided in polynomial time relative to some
tally oracle language. This tally strengthening of `P/poly ⊆ P^SPARSE` is proved here through the
truth-table reduction to `adviceTally`. -/
theorem exists_mem_TALLY_mem_PWithOracle_of_mem_PPolyOn (hA : A ∈ PPolyOn enc) :
    ∃ T ∈ TALLY, A ∈ PWithOracle T enc := by
  obtain ⟨T, hT, h⟩ := exists_mem_TALLY_polyTimeTruthTableReducible_of_mem_PPolyOn hA
  exact ⟨T, hT, polyTimeTuringReducible_bits_iff_mem_PWithOracle.mp h.polyTimeTuringReducible⟩

/-- **`P/poly = R_tt(TALLY)`**: a problem is in `P/poly` exactly when it has a polynomial-time
truth-table reduction to a tally language. -/
theorem mem_PPolyOn_iff_exists_mem_TALLY_polyTimeTruthTableReducible :
    A ∈ PPolyOn enc ↔ ∃ T ∈ TALLY, PolyTimeTruthTableReducible enc encBits A T :=
  ⟨exists_mem_TALLY_polyTimeTruthTableReducible_of_mem_PPolyOn, fun ⟨_, hT, h⟩ =>
    PWithOracle_subset_PPolyOn (TALLY_subset_SPARSE hT) enc
      (polyTimeTuringReducible_bits_iff_mem_PWithOracle.mp h.polyTimeTuringReducible)⟩

/-- **Meyer's theorem, with tally oracles**: a problem is in `P/poly` exactly when it is decided
in polynomial time relative to some tally oracle language. -/
theorem mem_PPolyOn_iff_exists_mem_TALLY_mem_PWithOracle :
    A ∈ PPolyOn enc ↔ ∃ T ∈ TALLY, A ∈ PWithOracle T enc :=
  ⟨exists_mem_TALLY_mem_PWithOracle_of_mem_PPolyOn, fun ⟨_, hT, h⟩ =>
    PWithOracle_subset_PPolyOn (TALLY_subset_SPARSE hT) enc h⟩

/-- **Meyer's theorem**: a problem is in `P/poly` exactly when it is decided in polynomial time
relative to some sparse oracle language [Hemaspaandra and Ogihara, p. 22][HemaspaandraOgihara2002].
-/
theorem mem_PPolyOn_iff_exists_mem_SPARSE_mem_PWithOracle :
    A ∈ PPolyOn enc ↔ ∃ S ∈ SPARSE encBits, A ∈ PWithOracle S enc :=
  ⟨fun hA => (exists_mem_TALLY_mem_PWithOracle_of_mem_PPolyOn hA).imp fun _ ⟨hT, h⟩ =>
    ⟨TALLY_subset_SPARSE hT, h⟩, fun ⟨_, hS, h⟩ => PWithOracle_subset_PPolyOn hS enc h⟩

/-- **`P/poly = P^SPARSE`** (Meyer) [Hemaspaandra and Ogihara, p. 22][HemaspaandraOgihara2002]:
the problems with circuits of polynomial size are those decided in polynomial time relative to a
sparse oracle language. -/
theorem PPolyOn_eq_iUnion_PWithOracle_SPARSE (enc : α ↪ List Bool) :
    PPolyOn enc = ⋃ S ∈ SPARSE encBits, PWithOracle S enc := by
  ext A
  rw [Set.mem_iUnion₂, mem_PPolyOn_iff_exists_mem_SPARSE_mem_PWithOracle]
  exact exists_congr fun _ => exists_prop.symm

/-- **`P/poly = P^TALLY`**: the problems with circuits of polynomial size are those decided in
polynomial time relative to a tally oracle language. -/
theorem PPolyOn_eq_iUnion_PWithOracle_TALLY (enc : α ↪ List Bool) :
    PPolyOn enc = ⋃ T ∈ TALLY, PWithOracle T enc := by
  ext A
  rw [Set.mem_iUnion₂, mem_PPolyOn_iff_exists_mem_TALLY_mem_PWithOracle]
  exact exists_congr fun _ => exists_prop.symm

/-- **`P/poly` is closed downward under polynomial-time truth-table reductions**: if `A ≤ₜₜᵖ B`
and `B ∈ P/poly`, then `A ∈ P/poly`. -/
theorem PolyTimeTruthTableReducible.mem_PPolyOn {β : Type} {encB : β ↪ List Bool} {B : Set β}
    (hred : PolyTimeTruthTableReducible enc encB A B) (hB : B ∈ PPolyOn encB) :
    A ∈ PPolyOn enc := by
  obtain ⟨L_B, hLB_pp, hLB_iff⟩ := hB
  obtain ⟨r, q, d, ⟨hr, hq, hd⟩, hA⟩ := hred
  have hA_tt : PolyTimeTruthTableReducible enc encBits A L_B :=
    ⟨r, fun p => encB (q p), d, ⟨hr, hq.encoding_comp, hd⟩, fun a => by
      rw [show (fun p => encB (q p)) ⁻¹' L_B = q ⁻¹' B from Set.ext fun p => (hLB_iff (q p)).symm]
      exact hA a⟩
  obtain ⟨S, hS, hLBS⟩ :=
    mem_PPolyOn_iff_exists_mem_SPARSE_mem_PWithOracle.mp (mem_PPolyOn_encBits_iff.mpr hLB_pp)
  exact PWithOracle_subset_PPolyOn hS enc (hA_tt.polyTimeTuringReducible.mem_PWithOracle hLBS)

/-! ### `NP/poly = NP^SPARSE = NP^TALLY` -/

open BitString in
/-- **Nondeterministic polynomial time relative to a sparse oracle is in `NP/poly`.** The advice at
length `n` lists the members of `S` no longer than the oracle words asked by the verifier. -/
theorem NPWithOracle_subset_NPPoly {S : Set (List Bool)} (hS : S ∈ SPARSE encBits)
    (enc : α ↪ List Bool) : NPWithOracle S enc ⊆ NPPoly enc := by
  intro L hL
  obtain ⟨p, V, hV, hLV⟩ := mem_NPWithOracle.1 hL
  obtain ⟨F, q, hF, hFS⟩ := hV.exists_listOracle_bool
  let m : Polynomial ℕ := q.comp (2 * Polynomial.X + 1 + p)
  obtain ⟨c, d, hadv⟩ := exists_length_encList_shortMembers_le hS
  let adv : ℕ → List Bool := fun n => encList encBits (shortMembers S (m.eval n))
  have hadvPoly : PolynomiallyBounded fun n => (adv n).length :=
    PolynomiallyBounded.mono_of_le (g := fun n => c * (m.eval n + 1) ^ d) (by fun_prop)
      fun _ => hadv _
  let D := Decoder.list Decoder.bits
  let B : Set (List Bool × α) :=
    {x | ∃ w : List Bool, w.length = p.eval (enc x.2).length ∧
      F ((x.2, w), D.decode x.1) = true}
  have hB : B ∈ NP (encProd encBits enc) := mem_NP.2
    ⟨p, fun y => F ((y.1.2, y.2.take (p.eval (enc y.1.2).length)), D.decode y.1.1),
      by polytime, fun x =>
        (List.exists_length_eq_take_iff (p.eval_mono (by enc_len))).symm⟩
  refine ⟨adv, hadvPoly, B, hB, fun a => (hLV a).trans (exists_congr fun w =>
    and_congr_right fun hw => ?_)⟩
  have hlen : q.eval (encProd enc encBits (a, w)).length = m.eval (enc a).length := by
    simp [m, hw]
  simp only [adv, D.decode_enc]
  rw [hFS (a, w) _ fun s hs => by simp [mem_shortMembers, hlen ▸ hs]]

/-- **`NP/poly ⊆ NP^TALLY`**: a problem in `NP/poly` is verified in nondeterministic polynomial
time relative to a tally oracle language storing padded framed advice in `adviceTally`. -/
theorem exists_mem_TALLY_mem_NPWithOracle_of_mem_NPPoly (hA : A ∈ NPPoly enc) :
    ∃ T ∈ TALLY, A ∈ NPWithOracle T enc := by
  obtain ⟨adv, hadv, B, hB, hAB⟩ := hA
  obtain ⟨pB, V, hV, hBV⟩ := mem_NP.1 hB
  obtain ⟨Q, hQ⟩ := (PolyBounded.of_polynomiallyBounded id hadv).exists_polynomial
  let P : Polynomial ℕ := 2 * Q + 1
  let adv' : ℕ → List Bool := fun n =>
    delimit (adv n) ++ List.replicate (P.eval n - (delimit (adv n)).length) false
  have hlen' (n : ℕ) : (adv' n).length = P.eval n := by
    have := hQ n
    enc_len [adv', id_eq, P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_one] at this ⊢
  let T : Set (List Bool) := adviceTally adv'
  have hTT : ComputableInPolyTimeWithOracle (encBits '' T)
      (truthTableAnswers ((fun p : α × ℕ => encUnary (Nat.pair (enc p.1).length p.2)) ⁻¹' T)
        (fun a => P.eval (enc a).length)) enc encBits :=
    computableInPolyTimeWithOracle_truthTableAnswers (by polytime) (by polytime)
  have hans (a : α) :
      truthTableAnswers ((fun p : α × ℕ => encUnary (Nat.pair (enc p.1).length p.2)) ⁻¹' T)
        (fun a => P.eval (enc a).length) a = adv' (enc a).length := by
    refine List.ext_getElem (by rw [length_truthTableAnswers, hlen']) fun i _ hi => ?_
    simp only [truthTableAnswers, List.getElem_ofFn, Set.mem_preimage, T,
      encUnary_pair_mem_adviceTally, List.getD_eq_getElem _ _ hi, Bool.decide_eq_true]
  have hadv_o : ComputableInPolyTimeWithOracle T (fun a => adv (enc a).length) enc encBits := by
    have himg : encBits '' T = T := Set.image_id T
    have h1 : ComputableInPolyTimeWithOracle T (fun a => adv' (enc a).length) enc encBits := by
      simpa only [himg, funext hans] using hTT
    exact (h1.map ComputableInPolyTime.undelimit).of_enc_eq fun a => by
      simp [adv', undelimit_delimit_append]
  let p : Polynomial ℕ := pB.comp (2 * Q + 1 + Polynomial.X)
  refine ⟨T, adviceTally_mem_TALLY adv', mem_NPWithOracle.2 ⟨p, fun x =>
    V ((adv (enc x.1).length, x.1),
      x.2.take (pB.eval (encProd encBits enc (adv (enc x.1).length, x.1)).length)),
    (hadv_o.preprocess (.fst enc encBits)).map_with
      (g := fun x u => V ((u, x.1), x.2.take (pB.eval (encProd encBits enc (u, x.1)).length)))
      (by polytime), fun a => ?_⟩⟩
  have hle : pB.eval (encProd encBits enc (adv (enc a).length, a)).length ≤
      p.eval (enc a).length := by
    rw [show p.eval (enc a).length = pB.eval ((2 * Q + 1 + Polynomial.X).eval (enc a).length) from
      Polynomial.eval_comp]
    exact pB.eval_mono <| by
      have := hQ (enc a).length
      simp only [length_encProd, encBits_apply, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat, id_eq] at this ⊢
      omega
  rw [hAB a, hBV (adv (enc a).length, a)]
  exact (List.exists_length_eq_take_iff hle).symm

/-- **Meyer's theorem for `NP`, with tally oracles**: a problem is in `NP/poly` exactly when it is
in `NP^T` for some tally oracle language `T`. -/
theorem mem_NPPoly_iff_exists_mem_TALLY_mem_NPWithOracle :
    A ∈ NPPoly enc ↔ ∃ T ∈ TALLY, A ∈ NPWithOracle T enc :=
  ⟨exists_mem_TALLY_mem_NPWithOracle_of_mem_NPPoly, fun ⟨_, hT, h⟩ =>
    NPWithOracle_subset_NPPoly (TALLY_subset_SPARSE hT) enc h⟩

/-- **Meyer's theorem for `NP`**: a problem is in `NP/poly` exactly when it is in `NP^S` for some
sparse oracle language `S`. -/
theorem mem_NPPoly_iff_exists_mem_SPARSE_mem_NPWithOracle :
    A ∈ NPPoly enc ↔ ∃ S ∈ SPARSE encBits, A ∈ NPWithOracle S enc :=
  ⟨fun hA => (exists_mem_TALLY_mem_NPWithOracle_of_mem_NPPoly hA).imp fun _ ⟨hT, h⟩ =>
    ⟨TALLY_subset_SPARSE hT, h⟩, fun ⟨_, hS, h⟩ => NPWithOracle_subset_NPPoly hS enc h⟩

/-- **`NP/poly = NP^SPARSE`**: the problems in `NP` with polynomial advice are those in `NP`
relative to a sparse oracle language. -/
theorem NPPoly_eq_iUnion_NPWithOracle_SPARSE (enc : α ↪ List Bool) :
    NPPoly enc = ⋃ S ∈ SPARSE encBits, NPWithOracle S enc := by
  ext A
  rw [Set.mem_iUnion₂, mem_NPPoly_iff_exists_mem_SPARSE_mem_NPWithOracle]
  exact exists_congr fun _ => exists_prop.symm

/-- **`NP/poly = NP^TALLY`**: the problems in `NP` with polynomial advice are those in `NP`
relative to a tally oracle language. -/
theorem NPPoly_eq_iUnion_NPWithOracle_TALLY (enc : α ↪ List Bool) :
    NPPoly enc = ⋃ T ∈ TALLY, NPWithOracle T enc := by
  ext A
  rw [Set.mem_iUnion₂, mem_NPPoly_iff_exists_mem_TALLY_mem_NPWithOracle]
  exact exists_congr fun _ => exists_prop.symm

end Cslib.Complexity
