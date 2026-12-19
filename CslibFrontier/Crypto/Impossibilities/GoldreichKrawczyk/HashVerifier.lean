/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Computability.Probabilistic.Oracle.CachedSampler
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Languages.Probabilistic.Oracle.Run
public import CslibFrontier.Probability.BitString
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
public import Mathlib.Data.ZMod.Defs
import CslibFrontier.Computability.Interactive.Security.Oracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Polynomial.Modular
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.BitString.ZModPow2
import CslibFrontier.Probability.KWiseIndependent.Polynomial
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import CslibFrontier.Probability.StatisticalDistance.UniformMod
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# Polynomial-Time `m`-Wise Independent Hash Verifier for Goldreich–Krawczyk

This companion module supplies the polynomial-time `(q + 1)`-wise independent hash verifier and
lazy-random-oracle equivalence used in `CslibFrontier.Crypto.Impossibilities.GoldreichKrawczyk`
(following the Goldreich–Krawczyk averaging step [GoldreichKrawczyk1996]).

Given a key `aux : List Bool` encoding `(p, [c₀, …, c_{m-1}])` via `encProd encNat (encList encNat)`
and a bit-string commitment `a : List Bool`, `evalPolyHashBits chalLen aux a`:
1. decodes `(p, coeffs)` in polynomial time via
   `Decoder.pair Decoder.nat (Decoder.list Decoder.nat)`,
2. embeds `a` injectively as `ofBits (a ++ [true])`,
3. evaluates `∑_{j < m} c_j · z^j mod p` in polynomial time via `Polynomial.evalCoeffListMod`, and
4. outputs the `chalLen` low-order bits via `BitString.lowBits`.

## Main results

* `Cslib.Crypto.Impossibilities.computableInPolyTime_evalPolyHashBits`: `evalPolyHashBits` is
  polynomial-time computable in `(chalLen, aux, a)`.
* `Cslib.Crypto.Impossibilities.length_encodePolyHashKey_le`: when `p ≤ 2 ^ (M + 1)`, every
  `m`-coefficient key has length at most `(m + 1) * (2 * (M + 2) + 1)`.
* `Cslib.Crypto.Impossibilities.closeTo_zmodLowBitsDist_uniformList`: statistical distance bound
  `CloseTo (zmodLowBitsDist p k) (BitString.uniformList k) (ENNReal.ofReal (2 ^ k / p))`.
* `Cslib.Crypto.Impossibilities.evalWithChallengeOracle_polynomialHash_eq_lazyChallenge`: for any
  `m`-query-bounded program whose queries have length at most `L` with prime `p ≥ 2 ^ (L + 1)`,
  averaging over a uniform degree-`< m` polynomial over `ZMod p` equals running against the lazy
  random oracle `lazyChallengeHandler (zmodLowBitsDist p k)`.
* `Cslib.Crypto.Impossibilities.uniform_polynomialHash_eval_eq`: for `m ≥ 1`, any nonzero modulus
  `p`, and ANY bit string `a` (of arbitrary length), the marginal distribution at `a` equals
  `zmodLowBitsDist p k`.
* `Cslib.Crypto.Impossibilities.advantage_runWith_lazyChallenge_zmod_le`: `m` lazy draws from
  `zmodLowBitsDist p k` vs `BitString.uniformList k` have distinguishing advantage at most
  `m * (2 ^ k / p)`.
-/

public section

namespace Cslib.Crypto.Impossibilities

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal Probability Cslib.Probability.PMF

/-! ### Challenge-oracle evaluation and lazy random oracle -/

/-- Evaluate a single-oracle `FunctionOracleComp Unit β` against a deterministic challenge function
`f : List Bool → List Bool`. -/
noncomputable def evalWithChallengeOracle {β : Type} (f : List Bool → List Bool)
    (prog : FunctionOracleComp Unit β) : PMF β :=
  ProbComp.eval (prog.run fun req => pure (f req.2))

/-- Unfolding equation for `evalWithChallengeOracle`. -/
theorem evalWithChallengeOracle_eq {β : Type} (f : List Bool → List Bool)
    (prog : FunctionOracleComp Unit β) :
    evalWithChallengeOracle f prog = ProbComp.eval (prog.run fun req => pure (f req.2)) := by
  rfl

/-- Returning a pure value makes no oracle query. -/
@[simp, scoped grind =]
theorem evalWithChallengeOracle_pure {β : Type} (f : List Bool → List Bool) (a : β) :
    evalWithChallengeOracle f (pure a) = PMF.pure a := by
  simp [evalWithChallengeOracle]

/-- Sequencing oracle computations composes `evalWithChallengeOracle` via `PMF.bind`. -/
@[simp, scoped grind =]
theorem evalWithChallengeOracle_bind {β γ : Type} (f : List Bool → List Bool)
    (prog : FunctionOracleComp Unit β) (next : β → FunctionOracleComp Unit γ) :
    evalWithChallengeOracle f (prog >>= next) =
      (evalWithChallengeOracle f prog).bind fun b => evalWithChallengeOracle f (next b) := by
  simp [evalWithChallengeOracle]

/-- Postprocessing commutes with `evalWithChallengeOracle`. -/
@[simp, scoped grind =]
theorem evalWithChallengeOracle_map {β γ : Type} (f : List Bool → List Bool) (g : β → γ)
    (prog : FunctionOracleComp Unit β) :
    evalWithChallengeOracle f (g <$> prog) = (evalWithChallengeOracle f prog).map g := by
  simp [evalWithChallengeOracle]

/-- Querying a deterministic challenge oracle returns `f q.2`. -/
@[simp, scoped grind =]
theorem evalWithChallengeOracle_query (f : List Bool → List Bool) (q : Unit × List Bool) :
    evalWithChallengeOracle f (ProbOracleComp.query q) = PMF.pure (f q.2) := by
  simp [evalWithChallengeOracle]

/-- Lazy random-oracle handler sampling each fresh commitment's challenge independently from
`chalDist : PMF (List Bool)` and memoizing repeated commitments. -/
noncomputable def lazyChallengeHandler (chalDist : PMF (List Bool)) :
    (Unit × List Bool) → List (List Bool × List Bool) →
      PMF (List Bool × List (List Bool × List Bool))
  | ((), a), cache => cachedDistOracle (fun _ => true) chalDist a cache

/-- Evaluating `lazyChallengeHandler` memoizes `chalDist` on the queried word `q.2`. -/
@[simp, scoped grind =]
theorem lazyChallengeHandler_apply (chalDist : PMF (List Bool)) (q : Unit × List Bool)
    (cache : List (List Bool × List Bool)) :
    lazyChallengeHandler chalDist q cache = Cslib.memoize (fun _ => chalDist) q.2 cache := by
  rcases q with ⟨⟨⟩, a⟩
  simp [lazyChallengeHandler, cachedDistOracle]

/-- Evaluating an unguarded `cachedSamplerOracle` agrees with `lazyChallengeHandler`. -/
theorem eval_cachedSamplerOracle_true_eq_lazyChallengeHandler (sample : ProbComp (List Bool)) :
    (fun (req : Unit × List Bool) (cache : List (List Bool × List Bool)) =>
      ProbComp.eval (cachedSamplerOracle (fun _ => true) sample req.2 cache)) =
      lazyChallengeHandler (ProbComp.eval sample) := by
  funext ⟨⟨⟩, a⟩ cache
  exact eval_cachedSamplerOracle (fun _ => true) sample a cache

/-! ### Polynomial-time keyed polynomial hash evaluator -/

/-- Total polynomial-time decoder for a polynomial-hash key `(prime, coeffs)`. -/
private def polyHashKeyDecoder : Decoder (encProd encNat (encList encNat)) :=
  Decoder.pair Decoder.nat (Decoder.list Decoder.nat)

/-- Evaluate the polynomial hash keyed by `aux` on commitment `a`, emitting `chalLen` bits. -/
def evalPolyHashBits (chalLen : ℕ) (aux a : List Bool) : List Bool :=
  let key := polyHashKeyDecoder.decode aux
  BitString.lowBits chalLen
    (Polynomial.evalCoeffListMod key.1 (ofBits (a ++ [true])) key.2)

/-- `evalPolyHashBits` always outputs a bit string of exact length `chalLen`. -/
@[simp, scoped grind =]
theorem length_evalPolyHashBits (chalLen : ℕ) (aux a : List Bool) :
    (evalPolyHashBits chalLen aux a).length = chalLen := by
  simp [evalPolyHashBits]

/-- `evalPolyHashBits` is polynomial-time computable in `(chalLen, aux, a)`. -/
theorem computableInPolyTime_evalPolyHashBits {β : Type} {enc : β ↪ List Bool}
    {chalLen : β → ℕ} {aux a : β → List Bool}
    (hc : ComputableInPolyTime chalLen enc encUnary)
    (haux : ComputableInPolyTime aux enc encBits)
    (ha : ComputableInPolyTime a enc encBits) :
    ComputableInPolyTime (fun x => evalPolyHashBits (chalLen x) (aux x) (a x)) enc encBits := by
  have hkey := polyHashKeyDecoder.computableInPolyTime.comp haux
  have h1 : ComputableInPolyTime (fun x => (polyHashKeyDecoder.decode (aux x)).1) enc encNat := by
    realize_ppt
  have h2 : ComputableInPolyTime (fun x => ofBits (a x ++ [true])) enc encNat :=
    ComputableInPolyTime.bitsToNat.comp (by realize_ppt)
  have h3 : ComputableInPolyTime (fun x => (polyHashKeyDecoder.decode (aux x)).2) enc
      (encList encNat) := by
    realize_ppt
  exact ComputableInPolyTime.bitsLow hc (ComputableInPolyTime.evalCoeffListMod h1 h2 h3)

/-- Encode a modulus `p` and coefficient vector `c : Fin m → ZMod p` as a key word. -/
def encodePolyHashKey {p m : ℕ} (c : Fin m → ZMod p) : List Bool :=
  encProd encNat (encList encNat) (p, List.ofFn fun i : Fin m => (c i).val)

/-- On an encoded key `(p, c)`, `evalPolyHashBits` computes the `chalLen` low-order bits of
`polynomialHash c (ofBits (a ++ [true]) : ZMod p)`. -/
private theorem evalPolyHashBits_encodePolyHashKey {p m : ℕ} [NeZero p] (chalLen : ℕ)
    (c : Fin m → ZMod p) (a : List Bool) :
    evalPolyHashBits chalLen (encodePolyHashKey c) a =
      BitString.lowBits chalLen
        (polynomialHash c (ofBits (a ++ [true]) : ZMod p)).val := by
  unfold evalPolyHashBits encodePolyHashKey
  rw [polyHashKeyDecoder.decode_enc]
  dsimp only
  let l : List ℕ := List.ofFn fun i : Fin m => (c i).val
  let r : ℕ := Polynomial.evalCoeffListMod p (ofBits (a ++ [true])) l
  have hr_lt : r < p := Polynomial.evalCoeffListMod_lt_modulus _ l
  have hr_cast : (r : ZMod p) = polynomialHash c (ofBits (a ++ [true]) : ZMod p) := by
    rw [Polynomial.natCast_evalCoeffListMod]
    let P : Polynomial (ZMod p) := Polynomial.ofCoeffList (l.map Nat.cast)
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [l, polynomialHash]
    · have hdeg : P.natDegree < m := by
        have hle := Polynomial.natDegree_ofCoeffList_le (l.map (Nat.cast : ℕ → ZMod p))
        have hlen : (l.map (Nat.cast : ℕ → ZMod p)).length = m := by simp [l]
        dsimp only [P]
        omega
      have hcoeff : (fun j : Fin m => P.coeff j) = c := funext fun j => by
        simp [P, l, Polynomial.coeff_ofCoeffList, List.getD_eq_getElem?_getD, j.isLt]
      rw [← polynomialHash_eq_eval P hdeg, hcoeff]
  change BitString.lowBits chalLen r = _
  rw [← hr_cast, ZMod.val_natCast_of_lt hr_lt]

/-- Polynomial length bound on `encodePolyHashKey c` whenever `p ≤ 2 ^ (M + 1)`. -/
theorem length_encodePolyHashKey_le {p m M : ℕ} [NeZero p] (hp : p ≤ 2 ^ (M + 1))
    (c : Fin m → ZMod p) :
    (encodePolyHashKey c).length ≤ (m + 1) * (2 * (M + 2) + 1) := by
  have hp_lt : p < 2 ^ (M + 2) :=
    hp.trans_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have hp_len : (encNat p).length ≤ M + 2 := length_encNat_le_of_lt_two_pow hp_lt
  have hlist_len : (encList encNat (List.ofFn fun i : Fin m => (c i).val)).length ≤
      m * (2 * (M + 2) + 1) := by
    have h := length_encList_le encNat (List.ofFn fun i : Fin m => (c i).val) (b := M + 2)
      fun x hx => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
        exact length_encNat_le_of_lt_two_pow ((ZMod.val_lt (c i)).trans hp_lt)
    simpa only [List.length_ofFn] using h
  simp only [encodePolyHashKey, length_encProd]
  nlinarith

/-! ### Injectivity of `ofBits (a ++ [true])` into `ZMod p` -/

/-- `a ↦ ofBits (a ++ [true])` is injective on all bit strings via `bits_ofBits_append_true`. -/
private theorem ofBits_append_true_injective :
    Function.Injective (fun a : List Bool => ofBits (a ++ [true])) := fun u v h =>
  List.append_inj_left' (by simpa only [bits_ofBits_append_true] using congrArg Nat.bits h) rfl

/-- On bit strings of length at most `L`, `a ↦ (ofBits (a ++ [true]) : ZMod p)` is injective
whenever `2 ^ (L + 1) ≤ p`. -/
private theorem natCast_ofBits_append_true_inj {p L : ℕ} (hp : 2 ^ (L + 1) ≤ p)
    {a b : List Bool} (ha : a.length ≤ L) (hb : b.length ≤ L)
    (h : (ofBits (a ++ [true]) : ZMod p) = (ofBits (b ++ [true]) : ZMod p)) : a = b := by
  have ha_lt : ofBits (a ++ [true]) < p :=
    (show ofBits (a ++ [true]) < 2 ^ (a.length + 1) by
      simpa using ofBits_lt_two_pow (a ++ [true])).trans_le
      ((Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_succ ha)).trans hp)
  have hb_lt : ofBits (b ++ [true]) < p :=
    (show ofBits (b ++ [true]) < 2 ^ (b.length + 1) by
      simpa using ofBits_lt_two_pow (b ++ [true])).trans_le
      ((Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_succ hb)).trans hp)
  have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt ha_lt, ZMod.val_natCast_of_lt hb_lt] at hval
  exact ofBits_append_true_injective hval

/-! ### Low-order bits of uniform `ZMod p` vs `BitString.uniformList k` -/

/-- Distribution of the `k` low-order bits of a uniformly random element of `ZMod p`. -/
noncomputable def zmodLowBitsDist (p k : ℕ) [NeZero p] : PMF (List Bool) :=
  (PMF.uniformOfFintype (ZMod p)).map fun y => BitString.lowBits k y.val

/-- Statistical closeness between the `k` low-order bits of a uniform element of `ZMod p` and
`BitString.uniformList k`, derived from `dist_map_natCast_uniformOfFintype_le_div` and
`uniformOfFintype_map_lowBits`. -/
theorem closeTo_zmodLowBitsDist_uniformList (p k : ℕ) [NeZero p] :
    CloseTo (zmodLowBitsDist p k) (BitString.uniformList k)
      (ENNReal.ofReal ((2 : ℝ) ^ k / p)) := by
  have hdist : dist ((PMF.uniformOfFintype (Fin p)).map fun x => (x.val : ZMod (2 ^ k)))
      (PMF.uniformOfFintype (ZMod (2 ^ k))) ≤ (2 : ℝ) ^ k / p := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      Cslib.Probability.PMF.dist_map_natCast_uniformOfFintype_le_div p (2 ^ k)
  have hclose := (closeTo_of_dist_le_ofReal hdist).map fun y : ZMod (2 ^ k) =>
    BitString.lowBits k y.val
  rw [BitString.uniformOfFintype_map_lowBits, PMF.map_comp] at hclose
  have hlhs : (PMF.uniformOfFintype (Fin p)).map
      ((fun y : ZMod (2 ^ k) => BitString.lowBits k y.val) ∘
        fun x : Fin p => (x.val : ZMod (2 ^ k))) =
      zmodLowBitsDist p k := by
    have hfun : ((fun y : ZMod (2 ^ k) => BitString.lowBits k y.val) ∘
        fun x : Fin p => (x.val : ZMod (2 ^ k))) = fun x : Fin p => BitString.lowBits k x.val :=
      funext fun x => by simp [ZMod.val_natCast, BitString.lowBits_mod_two_pow]
    rw [hfun, zmodLowBitsDist, ← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
    exact Cslib.Probability.PMF.uniformOfFintype_fin_bind p
      fun n => PMF.pure (BitString.lowBits k n)
  rwa [hlhs] at hclose

/-! ### Exact equivalence between `m`-wise independent polynomial hash and lazy random oracle -/

/-- Lazy handler sampling raw `ZMod p` field elements and returning their `k` low-order bits. -/
private noncomputable def lazyZModHandler (p k : ℕ) [NeZero p] :
    (Unit × List Bool) → List (List Bool × ZMod p) →
      PMF (List Bool × List (List Bool × ZMod p))
  | ((), a), cache =>
    match cache.lookup a with
    | some y => PMF.pure (BitString.lowBits k y.val, cache)
    | none =>
      (PMF.uniformOfFintype (ZMod p)).map fun y => (BitString.lowBits k y.val, (a, y) :: cache)

/-- Finset of degree-`< m` coefficient vectors consistent with a cache of `(commit, y)` pairs. -/
private def consistentCoeffs (p m : ℕ) [NeZero p] (cache : List (List Bool × ZMod p)) :
    Finset (Fin m → ZMod p) :=
  Finset.univ.filter fun c =>
    ∀ e ∈ cache, polynomialHash c (ofBits (e.1 ++ [true]) : ZMod p) = e.2

/-- Cache invariant for polynomial-hash conditioning: distinct keys, each of length `≤ L`, and
at most `m` entries. -/
private def ValidCache {p : ℕ} (L m : ℕ) (cache : List (List Bool × ZMod p)) : Prop :=
  (cache.map Prod.fst).Nodup ∧ (∀ e ∈ cache, e.1.length ≤ L) ∧ cache.length ≤ m

private theorem ValidCache.cons {p L m : ℕ} {cache : List (List Bool × ZMod p)}
    (h : ValidCache L m cache) {a : List Bool} (y : ZMod p)
    (ha : a.length ≤ L) (hlook : cache.lookup a = none) (hsize : cache.length + 1 ≤ m) :
    ValidCache L m ((a, y) :: cache) := by
  refine ⟨List.nodup_cons.mpr ⟨fun hmem => ?_, h.1⟩, fun e he => ?_, by simpa using hsize⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
    exact absurd (beq_self_eq_true e.1) (by simpa using List.lookup_eq_none_iff.mp hlook e he)
  · rcases List.mem_cons.mp he with rfl | he'
    · exact ha
    · exact h.2.1 e he'

private theorem card_consistentCoeffs {p m L : ℕ} [Fact p.Prime] (hp : 2 ^ (L + 1) ≤ p)
    {cache : List (List Bool × ZMod p)} (hV : ValidCache L m cache) :
    (consistentCoeffs p m cache).card * p ^ cache.length = p ^ m := by
  let emb : List Bool → ZMod p := fun a => (ofBits (a ++ [true]) : ZMod p)
  have hinj_cache : ∀ e₁ ∈ cache, ∀ e₂ ∈ cache, emb e₁.1 = emb e₂.1 → e₁ = e₂ := by
    intro e₁ h₁ e₂ h₂ heq
    have ha : e₁.1 = e₂.1 :=
      natCast_ofBits_append_true_inj hp (hV.2.1 e₁ h₁) (hV.2.1 e₂ h₂) heq
    have hval : some e₁.2 = some e₂.2 :=
      ((List.lookup_eq_some_iff_mem hV.1).mpr h₁).symm.trans
        (ha ▸ (List.lookup_eq_some_iff_mem hV.1).mpr h₂)
    exact Prod.ext ha (Option.some.inj hval)
  let T : Finset (ZMod p) := (cache.map fun e => emb e.1).toFinset
  have hT_card : T.card = cache.length := by
    rw [List.toFinset_card_of_nodup ((List.nodup_map_iff_inj_on hV.1.of_map).mpr hinj_cache),
      List.length_map]
  have hmem_T : ∀ z ∈ T, ∃ e ∈ cache, emb e.1 = z := fun z hz => by simpa [T] using hz
  let yFun : T → ZMod p := fun z => (hmem_T z.val z.property).choose.2
  have hfilt : consistentCoeffs p m cache =
      Finset.univ.filter (fun c : Fin m → ZMod p => T.restrict (polynomialHash c) = yFun) := by
    ext c
    simp only [consistentCoeffs, Finset.mem_filter, Finset.mem_univ, true_and, funext_iff,
      Finset.restrict, Subtype.forall]
    refine ⟨fun hc z hz => ?_, fun hc e he => ?_⟩
    · have hspec := (hmem_T z hz).choose_spec
      have h1 := hc _ hspec.1
      change polynomialHash c (emb (hmem_T z hz).choose.1) = yFun ⟨z, hz⟩ at h1
      rwa [hspec.2] at h1
    · have hz : emb e.1 ∈ T := List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, he, rfl⟩)
      have hspec := (hmem_T (emb e.1) hz).choose_spec
      simpa only [yFun, hinj_cache _ hspec.1 e he hspec.2] using hc (emb e.1) hz
  have hdens := (isKWiseIndependentHash_polynomialHash (F := ZMod p) m).dens_filter_restrict_eq
    (hT_card.le.trans hV.2.2) yFun
  rw [← hfilt, Finset.dens, Fintype.card_fun, Fintype.card_fin, ZMod.card, hT_card] at hdens
  have hp_pos : (0 : ℚ≥0) < (p : ℚ≥0) ^ cache.length := pow_pos (Nat.cast_pos.mpr (NeZero.pos p)) _
  have hpm_pos : (0 : ℚ≥0) < (p : ℚ≥0) ^ m := pow_pos (Nat.cast_pos.mpr (NeZero.pos p)) _
  have hq : ((consistentCoeffs p m cache).card : ℚ≥0) * (p : ℚ≥0) ^ cache.length =
      (p : ℚ≥0) ^ m := by
    have hmul := congrArg (· * ((p : ℚ≥0) ^ m * (p : ℚ≥0) ^ cache.length)) hdens
    field_simp [hp_pos.ne', hpm_pos.ne'] at hmul
    simpa only [Nat.cast_pow] using hmul
  exact_mod_cast hq

private theorem consistentCoeffs_nonempty {p m L : ℕ} [Fact p.Prime] (hp : 2 ^ (L + 1) ≤ p)
    {cache : List (List Bool × ZMod p)} (hV : ValidCache L m cache) :
    (consistentCoeffs p m cache).Nonempty := by
  have hcard := card_consistentCoeffs hp hV
  refine Finset.card_pos.mp ?_
  by_contra h0
  have hz : (consistentCoeffs p m cache).card = 0 := by omega
  rw [hz, zero_mul] at hcard
  have : 0 < p ^ m := pow_pos (NeZero.pos p) m
  omega

private theorem uniformOfFinset_consistentCoeffs_step {p m L : ℕ} [Fact p.Prime]
    (hp : 2 ^ (L + 1) ≤ p) {cache : List (List Bool × ZMod p)} (hV : ValidCache L m cache)
    {a : List Bool} (ha : a.length ≤ L) (hlook : cache.lookup a = none)
    (hsize : cache.length + 1 ≤ m) :
    PMF.uniformOfFinset (consistentCoeffs p m cache) (consistentCoeffs_nonempty hp hV) =
      (PMF.uniformOfFintype (ZMod p)).bind fun y =>
        PMF.uniformOfFinset (consistentCoeffs p m ((a, y) :: cache))
          (consistentCoeffs_nonempty hp (hV.cons y ha hlook hsize)) := by
  have hcard0 := card_consistentCoeffs hp hV
  ext c
  rw [PMF.bind_apply, PMF.uniformOfFinset_apply]
  by_cases hc : c ∈ consistentCoeffs p m cache
  · let y₀ : ZMod p := polynomialHash c (ofBits (a ++ [true]) : ZMod p)
    rw [ite_eq_left hc, tsum_eq_single y₀]
    · have hc' : c ∈ consistentCoeffs p m ((a, y₀) :: cache) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e he =>
          (List.mem_cons.mp he).elim (· ▸ rfl) ((Finset.mem_filter.mp hc).2 e)⟩
      have hcard1 := card_consistentCoeffs hp (hV.cons y₀ ha hlook hsize)
      simp only [List.length_cons, pow_succ] at hcard1
      have hrel : ((consistentCoeffs p m ((a, y₀) :: cache)).card : ENNReal) * (p : ENNReal) =
          ((consistentCoeffs p m cache).card : ENNReal) := by
        exact_mod_cast Nat.eq_of_mul_eq_mul_right (pow_pos (NeZero.pos p) cache.length)
          (by nlinarith [hcard1, hcard0])
      rw [PMF.uniformOfFintype_apply, PMF.uniformOfFinset_apply, ite_eq_left hc', ZMod.card,
        ← hrel, ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top p))
          (Or.inr (Nat.cast_ne_zero.mpr (NeZero.ne p))), mul_comm]
    · intro y hy
      rw [PMF.uniformOfFinset_apply, ite_eq_right fun h =>
        hy ((Finset.mem_filter.mp h).2 (a, y) (List.mem_cons_self ..)).symm, mul_zero]
  · rw [ite_eq_right hc]
    exact (tsum_eq_zero_iff.mpr fun y => by
      rw [PMF.uniformOfFinset_apply, ite_eq_right fun h => by
        simp only [consistentCoeffs, Finset.mem_filter] at h hc
        exact hc ⟨Finset.mem_univ _, fun e he => h.2 e (List.mem_cons_of_mem _ he)⟩, mul_zero]).symm

private theorem bind_consistentCoeffs_query_congr {β : Type} {p m k : ℕ} [NeZero p]
    (cache : List (List Bool × ZMod p)) (hne : (consistentCoeffs p m cache).Nonempty)
    {a : List Bool} {y : ZMod p} (hmem : (a, y) ∈ cache)
    (cont : List Bool → FunctionOracleComp Unit β) :
    (PMF.uniformOfFinset (consistentCoeffs p m cache) hne).bind (fun c =>
        evalWithChallengeOracle (fun b => evalPolyHashBits k (encodePolyHashKey c) b)
          (OracleComp.query (Sum.inr ((), a)) >>= cont)) =
      (PMF.uniformOfFinset (consistentCoeffs p m cache) hne).bind (fun c =>
        evalWithChallengeOracle (fun b => evalPolyHashBits k (encodePolyHashKey c) b)
          (cont (BitString.lowBits k y.val))) := by
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun c hc => ?_
  rw [PMF.mem_support_uniformOfFinset_iff] at hc
  have hpoly : polynomialHash c (ofBits (a ++ [true]) : ZMod p) = y :=
    (Finset.mem_filter.mp hc).2 (a, y) hmem
  change evalWithChallengeOracle _ (ProbOracleComp.query ((), a) >>= cont) = _
  rw [evalWithChallengeOracle_bind, evalWithChallengeOracle_query, PMF.pure_bind,
    evalPolyHashBits_encodePolyHashKey, hpoly]

private theorem evalWithChallengeOracle_polynomialHash_eq_lazyZMod {β : Type} {p m L k : ℕ}
    [Fact p.Prime] (hp : 2 ^ (L + 1) ≤ p)
    (prog : FunctionOracleComp Unit β) {r : ℕ} (hQ : prog.IsQueryBounded r)
    (hL : prog.QueriesSatisfy (fun q => q.2.length ≤ L))
    (cache : List (List Bool × ZMod p)) (hV : ValidCache L m cache)
    (hsize : cache.length + r ≤ m) :
    (PMF.uniformOfFinset (consistentCoeffs p m cache) (consistentCoeffs_nonempty hp hV)).bind
      (fun c => evalWithChallengeOracle
        (fun a => evalPolyHashBits k (encodePolyHashKey c) a) prog) =
      (ProbOracleComp.runWith (lazyZModHandler p k) prog cache).map Prod.fst := by
  induction hQ generalizing cache with
  | pure b r =>
    simp [evalWithChallengeOracle, ProbOracleComp.runWith_pure, PMF.bind_const]
  | liftBind q cont r' _ ih =>
    have hqL := OracleComp.QueriesSatisfy.liftBind_iff.mp hL
    cases q with
    | inl n =>
      have hstep (f : List Bool → List Bool) :
          evalWithChallengeOracle f (OracleComp.query (Sum.inl n) >>= cont) =
            (ProbComp.unifOracle n).bind fun x => evalWithChallengeOracle f (cont x) := by
        change ProbComp.eval ((ProbOracleComp.sample (ProbComp.unifFin n) >>= cont).run _) = _
        simp only [ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbComp.eval_bind,
          ProbComp.eval_unifFin]
        rfl
      rw [show ProbOracleComp.runWith (lazyZModHandler p k)
          (OracleComp.query (Sum.inl n) >>= cont) cache =
          (ProbComp.unifOracle n).bind fun x =>
            ProbOracleComp.runWith (lazyZModHandler p k) (cont x) cache by
        change ProbOracleComp.runWith _ (ProbOracleComp.sample (ProbComp.unifFin n) >>= cont) _ = _
        simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
          ProbComp.eval_unifFin, PMF.bind_map, Function.comp_def]
        rfl]
      simp only [hstep, PMF.map_bind]
      pmf_swap with x
      exact ih x (hqL.2 x) cache hV (by simpa using hsize)
    | inr uq =>
      rcases uq with ⟨⟨⟩, a⟩
      rw [show ProbOracleComp.runWith (lazyZModHandler p k)
          (OracleComp.query (Sum.inr ((), a)) >>= cont) cache =
          (lazyZModHandler p k ((), a) cache).bind fun res =>
            ProbOracleComp.runWith (lazyZModHandler p k) (cont res.1) res.2 by
        change ProbOracleComp.runWith _
          (ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
            ((), a) >>= cont) _ = _
        rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]]
      rw [PMF.map_bind]
      simp only [lazyZModHandler]
      cases hlook : cache.lookup a with
      | some y =>
        simp only [PMF.pure_bind]
        rw [bind_consistentCoeffs_query_congr cache _ (List.mem_of_lookup_eq_some hlook)]
        exact ih (BitString.lowBits k y.val) (hqL.2 _) cache hV (by simp at hsize; omega)
      | none =>
        rw [uniformOfFinset_consistentCoeffs_step hp hV hqL.1 hlook (by simp at hsize; omega),
          PMF.bind_bind, PMF.bind_map]
        refine congrArg (PMF.bind _) (funext fun y => ?_)
        rw [bind_consistentCoeffs_query_congr ((a, y) :: cache) _ (List.mem_cons_self ..)]
        exact ih (BitString.lowBits k y.val) (hqL.2 _) ((a, y) :: cache)
          (hV.cons y hqL.1 hlook (by simp at hsize; omega)) (by simp at hsize ⊢; omega)

/-- **Exact `m`-query polynomial-hash to lazy-oracle equivalence**: for any `m`-query-bounded
program `prog` whose queries have length at most `L`, with prime `p ≥ 2 ^ (L + 1)`, evaluating
`prog` against a uniform degree-`< m` polynomial hash over `ZMod p` produces the exact same output
distribution as running `prog` against `lazyChallengeHandler (zmodLowBitsDist p k)`. -/
theorem evalWithChallengeOracle_polynomialHash_eq_lazyChallenge {β : Type} {p m L k : ℕ}
    [Fact p.Prime] (hp : 2 ^ (L + 1) ≤ p)
    (prog : FunctionOracleComp Unit β) (hQ : prog.IsQueryBounded m)
    (hL : prog.QueriesSatisfy (fun q => q.2.length ≤ L)) :
    (PMF.uniformOfFintype (Fin m → ZMod p)).bind (fun c =>
        evalWithChallengeOracle (fun a => evalPolyHashBits k (encodePolyHashKey c) a) prog) =
      (ProbOracleComp.runWith (lazyChallengeHandler (zmodLowBitsDist p k)) prog []).map
        Prod.fst := by
  have hV0 : ValidCache (p := p) L m [] := ⟨by simp, by simp, Nat.zero_le m⟩
  have h1 := evalWithChallengeOracle_polynomialHash_eq_lazyZMod (m := m) (k := k) hp prog hQ hL
    [] hV0 (by simp)
  have hfin : PMF.uniformOfFinset (consistentCoeffs p m []) (consistentCoeffs_nonempty hp hV0) =
      PMF.uniformOfFintype (Fin m → ZMod p) := by
    ext c
    simp [PMF.uniformOfFinset_apply, PMF.uniformOfFintype_apply, consistentCoeffs]
  let rep : List (List Bool × ZMod p) → List (List Bool × List Bool) :=
    List.map fun e => (e.1, BitString.lowBits k e.2.val)
  have h2 := congrArg (PMF.map Prod.fst) (ProbOracleComp.runWith_map_state
    (lazyZModHandler p k) (lazyChallengeHandler (zmodLowBitsDist p k)) rep (fun q cache => by
      rcases q with ⟨⟨⟩, a⟩
      simp only [lazyZModHandler, lazyChallengeHandler_apply, Cslib.memoize, rep]
      rw [List.lookup_map_snd cache (fun y : ZMod p => BitString.lowBits k y.val) a]
      cases cache.lookup a <;>
        simp [zmodLowBitsDist, Function.comp_def, PMF.monad_pure_eq_pure,
          PMF.monad_bind_eq_bind, PMF.map]) prog [])
  simp only [PMF.map_comp, Function.comp_def, rep, List.map_nil] at h2
  rw [← hfin, h1, h2]

/-- **1-wise marginal uniformity on arbitrary-length commitments**: for `m ≥ 1`, any nonzero
modulus `p`, and any bit string `a` of arbitrary length,
`evalPolyHashBits k (encodePolyHashKey c) a` under a uniform `c : Fin m → ZMod p` is distributed as
`zmodLowBitsDist p k`. -/
theorem uniform_polynomialHash_eval_eq {p m : ℕ} [NeZero p] (hm : 1 ≤ m) (k : ℕ)
    (a : List Bool) :
    (PMF.uniformOfFintype (Fin m → ZMod p)).map
        (fun c => evalPolyHashBits k (encodePolyHashKey c) a) =
      zmodLowBitsDist p k := by
  let z : ZMod p := (ofBits (a ++ [true]) : ZMod p)
  have hcomp :
      (PMF.uniformOfFintype (Fin m → ZMod p)).map
        (fun c => evalPolyHashBits k (encodePolyHashKey c) a) =
      ((PMF.uniformOfFintype (Fin m → ZMod p)).map (fun c => polynomialHash c z)).map
        (fun y => BitString.lowBits k y.val) := by
    rw [PMF.map_comp]
    exact congrArg (fun f => (PMF.uniformOfFintype (Fin m → ZMod p)).map f)
      (funext fun c => evalPolyHashBits_encodePolyHashKey k c a)
  rw [hcomp, zmodLowBitsDist]
  congr 1
  cases m with
  | zero => omega
  | succ m =>
    rw [← PMF.uniformOfFintype_map_equiv (Fin.consEquiv fun _ : Fin (m + 1) => ZMod p),
      PMF.map_comp, ← PMF.uniformOfFintype_prod, PMF.map_bind]
    simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    rw [PMF.bind_comm]
    drop_uniform with c'
    change (PMF.uniformOfFintype (ZMod p)).map
      (fun c₀ => polynomialHash (Fin.consEquiv (fun _ : Fin (m + 1) => ZMod p) (c₀, c')) z) = _
    relabel_uniform (Equiv.addRight (∑ j : Fin m, c' j * z ^ (j.val + 1))) with c₀
    simp [polynomialHash, Fin.sum_univ_succ]

/-! ### `m`-query hybrid bound between `zmodLowBitsDist p k` and `BitString.uniformList k` -/

/-- Hybrid bound: running an `m`-query-bounded Boolean program against
`lazyChallengeHandler (zmodLowBitsDist p k)` versus `lazyChallengeHandler (BitString.uniformList k)`
changes the acceptance probability by at most `m * (2 ^ k / p)`. -/
theorem advantage_runWith_lazyChallenge_zmod_le {p k m : ℕ} [NeZero p]
    (prog : FunctionOracleComp Unit Bool) (hQ : prog.IsQueryBounded m)
    (cache : List (List Bool × List Bool)) :
    (Game.advantage
      ((ProbOracleComp.runWith (lazyChallengeHandler (zmodLowBitsDist p k)) prog cache).map
        Prod.fst)
      ((ProbOracleComp.runWith (lazyChallengeHandler (BitString.uniformList k)) prog cache).map
        Prod.fst) : ℝ) ≤
      (m : ℝ) * ((2 : ℝ) ^ k / p) := by
  have hclose := hQ.closeTo_runWith
    (left := OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
      (lazyChallengeHandler (zmodLowBitsDist p k)))
    (right := OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
      (lazyChallengeHandler (BitString.uniformList k)))
    (ε := ENNReal.ofReal ((2 : ℝ) ^ k / p)) (fun q s => by
      cases q with
      | inl n =>
        simpa only [Sum.elim_inl, Nat.cast_zero, zero_mul] using
          CloseTo.refl (StateT.lift (ProbComp.unifOracle n) s)
      | inr req =>
        rcases req with ⟨⟨⟩, a⟩
        simpa only [Sum.elim_inr, Nat.cast_one, one_mul, lazyChallengeHandler] using
          closeTo_cachedDistOracle (fun _ => true) (closeTo_zmodLowBitsDist_uniformList p k) a s)
    cache
  have hadv := Game.closeTo_iff_coe_advantage_le.mp (hclose.map Prod.fst)
  ennreal_to_real at hadv
  exact hadv

end Cslib.Crypto.Impossibilities
