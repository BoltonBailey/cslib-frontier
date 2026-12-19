/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.FineGrained.Randomized
public import CslibFrontier.Computability.Complexity.Parameterized.ColorCoding
public import CslibFrontier.Foundations.Data.BitString.Binary
public import CslibFrontier.Foundations.Data.BitString.List
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.LsbValue
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Foundations.Analysis.SpecialFunctions.DescFactorialExp
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Data.Nat.Bitwise.Sparse
import CslibFrontier.Tactic.PolyTime
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.BitIndices

/-!
# Randomized color coding for k-Path

Under a uniformly random vertex coloring `χ : V → Fin K` with `K ≥ k` colors, a fixed `k`-vertex
set `S` receives pairwise distinct colors with exact probability
`K.descFactorial k / K ^ k` (`Cslib.Complexity.ColorCoding.card_filter_injOn_colorings`,
`Cslib.Complexity.ColorCoding.colorful_prob_eq`). Increasing `K` from `k` to any `K ≥ k` can only
increase this probability, giving the color-coding probability lower bound
`exp (-k) ≤ k! / k ^ k ≤ K.descFactorial k / K ^ k`
(`Cslib.Complexity.ColorCoding.exp_neg_le_factorial_div_pow`,
`Cslib.Complexity.ColorCoding.factorial_div_pow_le_descFactorial_div_pow`,
`Cslib.Complexity.ColorCoding.exp_neg_le_colorful_prob`) [AlonYusterZwick1995] [CyganEtAl2015].

For a `LongPath` instance `⟨G, k⟩` with `1 ≤ k ≤ |V(G)|`, choosing `b = Nat.clog 2 k` uniform
random bits per vertex slot in `G.vertices` induces an exact uniform coloring into
`K = 2 ^ b` colors (`k ≤ K ≤ 2 * k`, with zero modulo bias). Running the color-coding dynamic
programming table (`Cslib.Complexity.ColorCoding.table`) on `N = 2 ^ (2 * k)` masks and checking
whether any mask with `k` set bits has a nonempty entry
(`Cslib.Complexity.ColorCoding.anyMaskOfCard`) succeeds on a yes-instance with probability at least
`exp (-k)` per trial (`Cslib.Complexity.ColorCoding.exp_neg_mul_le_acceptCount_singleTrial`) and
never accepts a no-instance. Repeating `N = 2 ^ (2 * k) ≥ exp k` independent trials
(`Cslib.Complexity.ColorCoding.randDecider`, reading
`Cslib.Complexity.ColorCoding.randCoinLength` fair random bits) reduces the false-negative
probability on yes-instances to at most `exp (-1) ≤ 1 / 2` while keeping zero false positives on
no-instances (`Cslib.Complexity.ColorCoding.randDecider_eq_false_of_not_mem`,
`Cslib.Complexity.ColorCoding.acceptCount_not_randDecider_le`).

*Resources.* Both `randCoinLength` and `randDecider` are computable in fixed-parameter tractable
time on multi-tape Turing machines
(`Cslib.Complexity.ColorCoding.computableInFPTTime_randCoinLength`,
`Cslib.Complexity.ColorCoding.computableInFPTTime_randDecider`), via unary padding by
`2 ^ (2 * min n k)` (`Turing.MultiTapeTM.ComputableInPolyTime.exists_computableInO_pad`). Packaging
the seed length and verifier yields a one-sided-error (`RP`-style) randomized single-exponential
FPT algorithm for `LongPath` in multi-tape Turing machine time `2 ^ (δ * k) * poly(|enc x|)` for
some constant `δ` (`Cslib.Complexity.LongPath_solvesWithErrorInExpTime_rp`)
[AlonYusterZwick1995] [CyganEtAl2015]. The constant `δ` is not explicit: the `O^*((2e)^k)`
RAM operation bound is not claimed for multi-tape machines.

## Main definitions

* `Cslib.Complexity.ColorCoding.anyMaskOfCard`: check whether `ColorCoding.table` on `N` masks
  records a colorful path on `k` vertices.
* `Cslib.Complexity.ColorCoding.decodeColors`: decode `m` blocks of `b` bits into vertex colors in
  `{0, …, 2 ^ b - 1}`.
* `Cslib.Complexity.ColorCoding.singleTrial`: one randomized color-coding trial.
* `Cslib.Complexity.ColorCoding.randCoinLength`: number of random bits read by `randDecider`.
* `Cslib.Complexity.ColorCoding.randDecider`: amplified one-sided-error (`RP`-style) verifier for
  `LongPath`.

## Main results

* `Cslib.Complexity.ColorCoding.card_filter_injOn_colorings`,
  `Cslib.Complexity.ColorCoding.colorful_prob_eq`: exact count and probability of colorings
  injective on a fixed vertex set `S`.
* `Cslib.Complexity.ColorCoding.exp_neg_le_factorial_div_pow`,
  `Cslib.Complexity.ColorCoding.factorial_div_pow_le_descFactorial_div_pow`,
  `Cslib.Complexity.ColorCoding.exp_neg_le_colorful_prob`: the color-coding probability bound
  `exp (-k) ≤ k! / k ^ k ≤ K.descFactorial k / K ^ k` for `K ≥ k` [CyganEtAl2015].
* `Cslib.Complexity.ColorCoding.exists_path_of_anyMaskOfCard`,
  `Cslib.Complexity.ColorCoding.anyMaskOfCard_of_colorful_path`,
  `Cslib.Complexity.ColorCoding.computableInPolyTime_anyMaskOfCard`: soundness, completeness, and
  polynomial-time computability (for unary `N` and `k`) of the multi-color DP check.
* `Cslib.Complexity.ColorCoding.exp_neg_mul_le_acceptCount_singleTrial`: single-trial success
  probability at least `exp (-k)`.
* `Cslib.Complexity.ColorCoding.randDecider_eq_false_of_not_mem`,
  `Cslib.Complexity.ColorCoding.acceptCount_not_randDecider_le`: zero false positives and
  false-negative error at most `exp (-1)` on `LongPath`.
* `Cslib.Complexity.ColorCoding.computableInFPTTime_randCoinLength`,
  `Cslib.Complexity.ColorCoding.computableInFPTTime_randDecider`: FPT-time computability of the
  coin-length function and deterministic verifier.
* `Cslib.Complexity.LongPath_solvesWithErrorInExpTime_rp`: `LongPath` is solved with one-sided
  `RP` error in multi-tape Turing machine time `2 ^ (δ * k) * poly(|enc x|)`
  [AlonYusterZwick1995] [CyganEtAl2015].

## References

* [N. Alon, R. Yuster, U. Zwick, *Color-coding*][AlonYusterZwick1995]
* [M. Cygan, F. V. Fomin, Ł. Kowalik, D. Lokshtanov, D. Marx, M. Pilipczuk, M. Pilipczuk,
  S. Saurabh, *Parameterized Algorithms*][CyganEtAl2015]
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

namespace ColorCoding

/-! ### Uniform random colorings -/

/-- Exact count of vertex colorings `χ : V → Fin K` that assign pairwise distinct colors to a fixed
set `S : Finset V`: `K.descFactorial S.card` choices on `S` and `K` arbitrary choices on each vertex
outside `S`. -/
theorem card_filter_injOn_colorings {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (K : ℕ) :
    (Finset.univ.filter fun χ : V → Fin K => Set.InjOn χ S).card =
      K.descFactorial S.card * K ^ (Fintype.card V - S.card) := by
  classical
  let e : (V → Fin K) ≃ (({v // v ∈ S} → Fin K) × ({v // v ∉ S} → Fin K)) :=
    Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ => Fin K)
  have heq : (Finset.univ.filter fun χ : V → Fin K => Set.InjOn χ S).card =
      ((Finset.univ.filter fun f : {v // v ∈ S} → Fin K => Function.Injective f) ×ˢ
        (Finset.univ : Finset ({v // v ∉ S} → Fin K))).card := by
    refine Finset.card_equiv e fun χ => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true, e,
      Equiv.piEquivPiSubtypeProd_apply]
    exact ⟨fun h a b hab => Subtype.ext (h a.property b.property hab),
      fun h a ha b hb hab => congrArg Subtype.val (h (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) hab)⟩
  rw [heq, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_subtype_compl, Fintype.card_coe]
  congr 1
  rw [← Fintype.card_subtype,
    Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding {v // v ∈ S} (Fin K)),
    Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe]

/-- Exact probability that a fixed vertex set `S : Finset V` is colorful under a uniformly random
coloring `χ : V → Fin K` (`0 < K`): `K.descFactorial S.card / K ^ S.card`. -/
theorem colorful_prob_eq {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) {K : ℕ} (hK : 0 < K) :
    ((Finset.univ.filter fun χ : V → Fin K => Set.InjOn χ S).card : ℝ) /
      (Fintype.card (V → Fin K) : ℝ) =
      (K.descFactorial S.card : ℝ) / (K : ℝ) ^ S.card := by
  have hS : S.card ≤ Fintype.card V := Finset.card_le_univ S
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  rw [card_filter_injOn_colorings, Fintype.card_fun, Fintype.card_fin]
  push_cast
  have hpow : (K : ℝ) ^ Fintype.card V =
      (K : ℝ) ^ S.card * (K : ℝ) ^ (Fintype.card V - S.card) := by
    rw [← pow_add, Nat.add_sub_of_le hS]
  rw [hpow, mul_div_mul_right _ _ (pow_ne_zero _ hKpos.ne')]

/-- Elementary factorial lower bound: `exp (-k) ≤ k! / k ^ k` for every `k : ℕ`. -/
theorem exp_neg_le_factorial_div_pow (k : ℕ) :
    Real.exp (-(k : ℝ)) ≤ (k.factorial : ℝ) / (k : ℝ) ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hpow : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) :=
    Real.pow_div_factorial_le_exp (x := (k : ℝ)) (Nat.cast_nonneg k) k
  have hpos : 0 < (k : ℝ) ^ k / (k.factorial : ℝ) := by positivity
  rw [Real.exp_neg]
  calc (Real.exp (k : ℝ))⁻¹
      ≤ ((k : ℝ) ^ k / (k.factorial : ℝ))⁻¹ := inv_anti₀ hpos hpow
    _ = (k.factorial : ℝ) / (k : ℝ) ^ k := inv_div _ _

/-- Increasing the number of colors from `k` to `K ≥ k` only increases the probability that a fixed
`k`-set is colorful: `k! / k ^ k ≤ K.descFactorial k / K ^ k`. -/
theorem factorial_div_pow_le_descFactorial_div_pow {k K : ℕ} (hkK : k ≤ K) :
    (k.factorial : ℝ) / (k : ℝ) ^ k ≤ (K.descFactorial k : ℝ) / (K : ℝ) ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hK' : (0 : ℝ) < K := by exact_mod_cast (hk.trans_le hkK)
  rw [← Nat.descFactorial_self k, Nat.cast_descFactorial_div_pow, Nat.cast_descFactorial_div_pow]
  refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i hi => ?_
  have hik : i < k := Finset.mem_range.1 hi
  rw [Nat.cast_sub hik.le, Nat.cast_sub (hik.le.trans hkK), sub_div, sub_div,
    div_self hk'.ne', div_self hK'.ne']
  have hdiv : (i : ℝ) / K ≤ (i : ℝ) / k :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg i) hk' (by exact_mod_cast hkK)
  linarith

/-- **Color-coding probability bound** [CyganEtAl2015]: under a uniformly random coloring
`χ : V → Fin K` with `K ≥ S.card` colors (`0 < K`), a fixed vertex set `S` is colorful with
probability at least `exp (-S.card)` (via
`K.descFactorial S.card / K ^ S.card ≥ S.card ! / S.card ^ S.card ≥ exp (-S.card)`). -/
theorem exp_neg_le_colorful_prob {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) {K : ℕ} (hSK : S.card ≤ K) (hK : 0 < K) :
    Real.exp (-(S.card : ℝ)) ≤
      ((Finset.univ.filter fun χ : V → Fin K => Set.InjOn χ S).card : ℝ) /
        (Fintype.card (V → Fin K) : ℝ) := by
  rw [colorful_prob_eq S hK]
  exact (exp_neg_le_factorial_div_pow S.card).trans (factorial_div_pow_le_descFactorial_div_pow hSK)

/-! ### Generalized colorful-path check over masks of a given cardinality -/

/-- Check whether the dynamic programming table on `N` color-set masks records a colorful path on
`k` vertices (some mask `m < N` with `k` set bits has a nonempty table entry). -/
@[expose]
def anyMaskOfCard (G : Graph) (cs : List ℕ) (k N : ℕ) : Bool :=
  let T := table G (colorOf G cs) N
  (List.range N).any fun m => (m.bits.countP id == k) && !(T.getD m []).isEmpty

private theorem bits_countP_id_eq_length_bitIndices (m : ℕ) :
    m.bits.countP id = m.bitIndices.length := by
  induction m using Nat.binaryRec with
  | zero => simp
  | bit b n ih =>
    cases b
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · simp only [Nat.bits_append_bit n false (fun h => absurd h hn.ne'),
          Nat.bitIndices_bit_false, List.countP_cons, List.length_map, id_eq,
          Bool.false_eq_true, ↓reduceIte, Nat.add_zero, ih]
    · simp only [Nat.bits_append_bit n true (fun _ => by decide),
        Nat.bitIndices_bit_true, List.countP_cons, List.length_cons, List.length_map,
        id_eq, ↓reduceIte, ih]

/-- Soundness of `anyMaskOfCard`: accepting implies the graph has a colorful simple path on `k`
vertices. -/
theorem exists_path_of_anyMaskOfCard {G : Graph} {cs : List ℕ} {k N : ℕ}
    (h : anyMaskOfCard G cs k N = true) :
    ∃ p : List ℕ, G.IsVertexPath p ∧ p.length = k ∧ (p.map (colorOf G cs)).Nodup := by
  simp only [anyMaskOfCard, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
    Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
  obtain ⟨m, hmN, hcnt, hne⟩ := h
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨p, hp, hnd, hbits⟩ := reaches_iff_exists.1 ((mem_table_getD hmN).1 hv)
  refine ⟨p ++ [v], hp, ?_, hnd⟩
  have hfs : m.bitIndices.toFinset = ((p ++ [v]).map (colorOf G cs)).toFinset :=
    Finset.ext fun c => by rw [List.mem_toFinset, List.mem_toFinset, Nat.mem_bitIndices, hbits]
  rw [← List.length_map (f := colorOf G cs), ← List.toFinset_card_of_nodup hnd, ← hfs,
    List.toFinset_card_of_nodup Nat.bitIndices_nodup, ← bits_countP_id_eq_length_bitIndices, hcnt]

/-- Completeness of `anyMaskOfCard`: any colorful simple path on `k > 0` vertices whose colors all
lie below `K` is detected whenever `2 ^ K ≤ N`. -/
theorem anyMaskOfCard_of_colorful_path {G : Graph} {cs : List ℕ} {k K N : ℕ}
    (hk : 0 < k) (hKN : 2 ^ K ≤ N) {p : List ℕ} (hp : G.IsVertexPath p) (hlen : p.length = k)
    (hnd : (p.map (colorOf G cs)).Nodup) (hlt : ∀ v ∈ p, colorOf G cs v < K) :
    anyMaskOfCard G cs k N = true := by
  rcases List.eq_nil_or_concat' p with rfl | ⟨L, v, rfl⟩
  · exact absurd hlen.symm hk.ne'
  let S : Finset ℕ := ((L ++ [v]).map (colorOf G cs)).toFinset
  let m : ℕ := ∑ c ∈ S, 2 ^ c
  have hm_lt : m < 2 ^ K := Nat.geomSum_lt Nat.one_lt_two fun c hc => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hc)
    exact hlt u hu
  have hmN : m < N := hm_lt.trans_le hKN
  have hbits (c : ℕ) : m.testBit c = true ↔ c ∈ (L ++ [v]).map (colorOf G cs) := by
    rw [Cslib.ForMathlib.Nat.testBit_sum_two_pow, List.mem_toFinset]
  have hreach : Reaches G (colorOf G cs) m v := reaches_iff_exists.2 ⟨L, hp, hnd, hbits⟩
  have hfs : m.bitIndices.toFinset = S :=
    Finset.ext fun c => by rw [List.mem_toFinset, Nat.mem_bitIndices, hbits, List.mem_toFinset]
  have hcnt : m.bits.countP id = k := by
    rw [bits_countP_id_eq_length_bitIndices, ← List.toFinset_card_of_nodup Nat.bitIndices_nodup,
      hfs, List.toFinset_card_of_nodup hnd, List.length_map, hlen]
  simp only [anyMaskOfCard, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
    Bool.not_eq_true', List.isEmpty_eq_false_iff]
  exact ⟨m, hmN, hcnt, List.ne_nil_of_mem ((mem_table_getD hmN).2 hreach)⟩

/-! ### Randomized single-trial and amplified RP-style verifier -/

/-- Decode `m` consecutive `b`-bit blocks from `bits` into a list of `m` vertex colors in
`{0, …, 2 ^ b - 1}` (little-endian per block via `Cslib.BitString.lsbValue`). -/
@[expose]
def decodeColors (m b : ℕ) (bits : List Bool) : List ℕ :=
  (BitString.listRows m b bits).map BitString.lsbValue

/-- One randomized trial of color coding on `x = ⟨G, k⟩` with `N` DP masks: sets
`k' = min |V(G)| k`, reads `G.vertices.length * Nat.clog 2 k'` random bits as a uniform
`2 ^ Nat.clog 2 k'`-coloring, and calls `anyMaskOfCard` with target length `k'`. Because `k'` is
capped at `|V(G)|` (number of distinct vertices), soundness for `LongPath` requires `k ≤ |V(G)|`,
which `randDecider` checks up front. -/
@[expose]
def singleTrial (x : LongPathInstance) (N : ℕ) (bits : List Bool) : Bool :=
  let k := min x.graph.distinctVertices.length x.target
  let b := Nat.clog 2 k
  anyMaskOfCard x.graph (decodeColors x.graph.vertices.length b bits) k N

/-- Number of random bits read by `ColorCoding.randDecider` on `x = ⟨G, k⟩`: `0` when `k = 0` or
`k > |V(G)|` (decided deterministically), and
`2 ^ (2 * k) * (G.vertices.length * Nat.clog 2 k)` otherwise. -/
@[expose]
def randCoinLength (x : LongPathInstance) : ℕ :=
  if x.target == 0 || decide (x.graph.distinctVertices.length < x.target) then 0
  else 2 ^ (2 * min x.graph.distinctVertices.length x.target) *
    (x.graph.vertices.length * Nat.clog 2 (min x.graph.distinctVertices.length x.target))

/-- **One-sided-error (`RP`-style) randomized color-coding verifier for `LongPath`**
[AlonYusterZwick1995] [CyganEtAl2015]: decides `k = 0` and `k > |V(G)|` deterministically, and
otherwise runs `2 ^ (2 * k)` independent trials of `singleTrial` on consecutive blocks of the
random tape `p.2`. -/
@[expose]
def randDecider (p : LongPathInstance × List Bool) : Bool :=
  if p.1.target == 0 then true
  else if p.1.graph.distinctVertices.length < p.1.target then false
  else
    let k := min p.1.graph.distinctVertices.length p.1.target
    let N := 2 ^ (2 * k)
    let width := p.1.graph.vertices.length * Nat.clog 2 k
    (BitString.listRows N width p.2).any fun row => singleTrial p.1 N row

/-- **Single-trial acceptance lower bound**: on a yes-instance `⟨G, k⟩ ∈ LongPath` with `0 < k`,
each trial using `N ≥ 2 ^ (2 ^ Nat.clog 2 k)` masks accepts at least an `exp (-k)` fraction of the
`G.vertices.length * Nat.clog 2 k`-bit random strings. -/
theorem exp_neg_mul_le_acceptCount_singleTrial {x : LongPathInstance} {N : ℕ}
    (hx : x ∈ LongPath) (hk : 0 < x.target) (hN : 2 ^ (2 ^ Nat.clog 2 x.target) ≤ N) :
    Real.exp (-(x.target : ℝ)) * (2 : ℝ) ^ (x.graph.vertices.length * Nat.clog 2 x.target) ≤
      (acceptCount (fun q => singleTrial q.1 N q.2) x
        (x.graph.vertices.length * Nat.clog 2 x.target) : ℝ) := by
  classical
  obtain ⟨G, k⟩ := x
  obtain ⟨p, hp, hlen⟩ := hx
  have hkn : k ≤ G.distinctVertices.length := hlen.symm.trans_le hp.length_le
  set m : ℕ := G.vertices.length
  set b : ℕ := Nat.clog 2 k
  set K : ℕ := 2 ^ b
  have hkK : k ≤ K := Nat.le_pow_clog Nat.one_lt_two k
  have hKpos : 0 < K := Nat.two_pow_pos b
  let idxOfPath (i : Fin p.length) : Fin m :=
    ⟨G.vertices.idxOf p[i.val], List.idxOf_lt_length_of_mem (hp.2.1 _ (List.getElem_mem i.isLt))⟩
  have hidx_inj : Function.Injective idxOfPath := fun i j hij => by
    have hval : G.vertices.idxOf p[i.val] = G.vertices.idxOf p[j.val] := congrArg Fin.val hij
    have hli : G.vertices.idxOf p[i.val] < G.vertices.length :=
      List.idxOf_lt_length_of_mem (hp.2.1 _ (List.getElem_mem i.isLt))
    have hlj : G.vertices.idxOf p[j.val] < G.vertices.length :=
      List.idxOf_lt_length_of_mem (hp.2.1 _ (List.getElem_mem j.isLt))
    have hpij : p[i.val] = p[j.val] := by
      calc p[i.val] = G.vertices[G.vertices.idxOf p[i.val]]'hli := (List.getElem_idxOf hli).symm
        _ = G.vertices[G.vertices.idxOf p[j.val]]'hlj := by simp [hval]
        _ = p[j.val] := List.getElem_idxOf hlj
    exact Fin.ext ((List.Nodup.getElem_inj_iff hp.1).1 hpij)
  let S : Finset (Fin m) := Finset.univ.image idxOfPath
  have hScard : S.card = k := by
    rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_univ, Fintype.card_fin, hlen]
  let e : BitString (m * b) ≃ (Fin m → Fin K) :=
    BitString.blocksEquiv.trans (Equiv.piCongrRight fun _ => BitString.equivFin b)
  have hcolor (w : BitString (m * b)) (v : ℕ) (hv : v ∈ G.vertices) :
      colorOf G (decodeColors m b (List.ofFn w)) v =
        (e w ⟨G.vertices.idxOf v, List.idxOf_lt_length_of_mem hv⟩).val := by
    have hlt : G.vertices.idxOf v < m := List.idxOf_lt_length_of_mem hv
    simp only [colorOf, decodeColors, BitString.listRows_ofFn, List.map_ofFn, Function.comp_def,
      BitString.lsbValue_ofFn, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt, ↓reduceDIte,
      Option.getD_some, e, Equiv.trans_apply, Equiv.piCongrRight_apply,
      BitString.blocksEquiv_apply, Pi.map_apply]
  have hcard_eq : (Finset.univ.filter fun w : BitString (m * b) => Set.InjOn (e w) S).card =
      (Finset.univ.filter fun χ : Fin m → Fin K => Set.InjOn χ S).card :=
    Finset.card_equiv e fun _ => by simp
  have hsub : (Finset.univ.filter fun w : BitString (m * b) => Set.InjOn (e w) S).card ≤
      acceptCount (fun q => singleTrial q.1 N q.2) ⟨G, k⟩ (m * b) := by
    refine Finset.card_le_card fun w hw => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    simp only [singleTrial, Nat.min_eq_right hkn]
    refine anyMaskOfCard_of_colorful_path hk hN hp hlen ?_ (fun v hv => by
      rw [hcolor w v (hp.2.1 v hv)]
      exact (e w _).isLt)
    refine (List.nodup_map_iff_inj_on hp.1).2 fun u hu v hv huv => ?_
    rw [hcolor w u (hp.2.1 u hu), hcolor w v (hp.2.1 v hv)] at huv
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hu
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hv
    have heq_idx : idxOfPath ⟨i, hi⟩ = idxOfPath ⟨j, hj⟩ :=
      hw (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        (Finset.mem_image_of_mem _ (Finset.mem_univ _)) (Fin.ext huv)
    exact congrArg (fun t : Fin p.length => p[t.val]) (hidx_inj heq_idx)
  have hprob := exp_neg_le_colorful_prob S (hScard.symm ▸ hkK) hKpos
  rw [hScard, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hprob
  have hpow : ((K ^ m : ℕ) : ℝ) = (2 : ℝ) ^ (m * b) := by
    simp only [K, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, Nat.mul_comm]
  rw [hpow, le_div_iff₀ (by positivity)] at hprob
  exact hprob.trans (by exact_mod_cast hcard_eq.symm.trans_le hsub)

/-- **Zero false positives**: `ColorCoding.randDecider` rejects every no-instance of `LongPath` on
every random string `w`. -/
theorem randDecider_eq_false_of_not_mem {x : LongPathInstance} (hx : x ∉ LongPath)
    (w : List Bool) : randDecider (x, w) = false := by
  obtain ⟨G, k⟩ := x
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact absurd (mem_LongPath_zero G) hx
  unfold randDecider
  simp only [beq_eq_false_iff_ne.2 hk.ne', Bool.false_eq_true, ↓reduceIte]
  split_ifs with hlt
  · rfl
  · rw [List.any_eq_false]
    intro row _ htrue
    have hkn : k ≤ G.distinctVertices.length := Nat.le_of_not_lt hlt
    simp only [singleTrial, Nat.min_eq_right hkn] at htrue
    obtain ⟨p, hp, hlen, -⟩ := exists_path_of_anyMaskOfCard htrue
    exact hx ⟨p, hp, hlen⟩

/-- For `k ≥ 1`, the power-of-two color palette size `2 ^ Nat.clog 2 k` is at most `2 * k`. -/
private theorem two_pow_clog_two_le_two_mul {k : ℕ} (hk : 0 < k) :
    2 ^ Nat.clog 2 k ≤ 2 * k := by
  rcases Nat.eq_or_lt_of_le hk with rfl | hk1
  · decide
  have hpos : 0 < Nat.clog 2 k := Nat.clog_pos Nat.one_lt_two hk1
  have hpred : 2 ^ (Nat.clog 2 k - 1) < k := Nat.pow_pred_clog_lt_self 2 hk1
  calc 2 ^ Nat.clog 2 k
      = 2 * 2 ^ (Nat.clog 2 k - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hpos]
    _ ≤ 2 * k := Nat.mul_le_mul_left 2 hpred.le

/-- **One-sided error bound on yes-instances**: on every `x ∈ LongPath`, `ColorCoding.randDecider`
rejects at most an `exp (-1)` fraction of random strings of length `randCoinLength x`. -/
theorem acceptCount_not_randDecider_le {x : LongPathInstance} (hx : x ∈ LongPath) :
    (acceptCount (fun q => !randDecider q) x (randCoinLength x) : ℝ) ≤
      Real.exp (-1) * (2 : ℝ) ^ randCoinLength x := by
  obtain ⟨G, k⟩ := x
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [randCoinLength, randDecider, acceptCount_zero, (Real.exp_pos (-1)).le]
  obtain ⟨p, hp, hlen⟩ := hx
  have hkn : k ≤ G.distinctVertices.length := hlen.symm.trans_le hp.length_le
  have hnotlt : ¬ G.distinctVertices.length < k := Nat.not_lt.2 hkn
  set m : ℕ := G.vertices.length
  set b : ℕ := Nat.clog 2 k
  set N : ℕ := 2 ^ (2 * k)
  have hcoin : randCoinLength ⟨G, k⟩ = N * (m * b) := by
    simp [randCoinLength, hk.ne', hnotlt, Nat.min_eq_right hkn, N, m, b]
  have hN : 2 ^ (2 ^ b) ≤ N := Nat.pow_le_pow_right (by norm_num) (two_pow_clog_two_le_two_mul hk)
  have hsingle := exp_neg_mul_le_acceptCount_singleTrial ⟨p, hp, hlen⟩ hk hN
  have hsingle_fail :
      (acceptCount (fun q => !singleTrial q.1 N q.2) ⟨G, k⟩ (m * b) : ℝ) ≤
        (1 - Real.exp (-(k : ℝ))) * (2 : ℝ) ^ (m * b) := by
    have hsum : (acceptCount (fun q => singleTrial q.1 N q.2) ⟨G, k⟩ (m * b) : ℝ) +
        (acceptCount (fun q => !singleTrial q.1 N q.2) ⟨G, k⟩ (m * b) : ℝ) =
        (2 : ℝ) ^ (m * b) := by
      exact_mod_cast acceptCount_add_acceptCount_not (fun q => singleTrial q.1 N q.2) ⟨G, k⟩ (m * b)
    linarith
  have hcount : acceptCount (fun q => !randDecider q) ⟨G, k⟩ (N * (m * b)) =
      (acceptCount (fun q => !singleTrial q.1 N q.2) ⟨G, k⟩ (m * b)) ^ N := by
    rw [acceptCount, acceptCount, ← BitString.card_filter_forall_block N (m * b)
      (fun u => (!singleTrial ⟨G, k⟩ N (List.ofFn u)) = true)]
    refine congrArg Finset.card (Finset.filter_congr fun r _ => ?_)
    simp only [randDecider, beq_eq_false_iff_ne.2 hk.ne', Bool.false_eq_true, ↓reduceIte, hnotlt,
      Nat.min_eq_right hkn, BitString.listRows_ofFn, Bool.not_eq_true', List.any_eq_false,
      List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff, Bool.not_eq_true, N, m, b]
  have hexp_le_N : Real.exp (k : ℝ) ≤ (N : ℝ) := by
    calc Real.exp (k : ℝ) = Real.exp 1 ^ k := by rw [← Real.exp_natCast_mul, mul_one]
      _ ≤ (4 : ℝ) ^ k := pow_le_pow_left₀ (Real.exp_pos 1).le
          (Real.exp_one_lt_three.le.trans (by norm_num)) k
      _ = (N : ℝ) := by
        simp only [N, Nat.cast_pow, Nat.cast_ofNat, pow_mul]
        norm_num
  have h1 : (1 : ℝ) ≤ (N : ℝ) * Real.exp (-(k : ℝ)) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, one_le_div (Real.exp_pos _)]
    exact hexp_le_N
  have hpow_le : (1 - Real.exp (-(k : ℝ))) ^ N ≤ Real.exp (-1) :=
    Real.one_sub_pow_le_exp (Real.exp_le_one_iff.2 (neg_nonpos.2 (Nat.cast_nonneg k))) h1
  rw [hcoin, hcount]
  calc ((acceptCount (fun q => !singleTrial q.1 N q.2) ⟨G, k⟩ (m * b) ^ N : ℕ) : ℝ)
      = (acceptCount (fun q => !singleTrial q.1 N q.2) ⟨G, k⟩ (m * b) : ℝ) ^ N := by
        push_cast
        rfl
    _ ≤ ((1 - Real.exp (-(k : ℝ))) * (2 : ℝ) ^ (m * b)) ^ N :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hsingle_fail N
    _ = (1 - Real.exp (-(k : ℝ))) ^ N * (2 : ℝ) ^ (N * (m * b)) := by
        rw [mul_pow, ← pow_mul, Nat.mul_comm (m * b) N]
    _ ≤ Real.exp (-1) * (2 : ℝ) ^ (N * (m * b)) :=
        mul_le_mul_of_nonneg_right hpow_le (by positivity)

/-! ### Multi-tape Turing machine complexity (padding by `2 ^ (2 * min n k)`) -/

private def randExponent (x : LongPathInstance) : ℕ :=
  2 * min x.graph.distinctVertices.length x.target

private def randCoinLengthPad (p : LongPathInstance × ℕ) : ℕ :=
  if p.1.target == 0 || decide (p.1.graph.distinctVertices.length < p.1.target) then 0
  else p.2 * (p.1.graph.vertices.length *
    Nat.clog 2 (min p.1.graph.distinctVertices.length p.1.target))

private def randDeciderPad (p : (LongPathInstance × List Bool) × ℕ) : Bool :=
  if p.1.1.target == 0 then true
  else if p.1.1.graph.distinctVertices.length < p.1.1.target then false
  else
    let k := min p.1.1.graph.distinctVertices.length p.1.1.target
    let width := p.1.1.graph.vertices.length * Nat.clog 2 k
    (BitString.listRows p.2 width p.1.2).any fun row => singleTrial p.1.1 p.2 row

section PolyTimeHelpers

open scoped ColorCoding
open ComputableInPolyTime

private theorem computableInPolyTime_randExponent :
    ComputableInPolyTime randExponent encLongPath encUnary :=
  unary_mul' (const 2) (binary_min_unary' (by polytime) (by polytime))

private theorem computableInPolyTime_randCoinLengthPad :
    ComputableInPolyTime randCoinLengthPad (encProd encLongPath encUnary) encUnary := by
  let enc := encProd encLongPath encUnary
  have hmin : ComputableInPolyTime
      (fun p : LongPathInstance × ℕ => min p.1.graph.distinctVertices.length p.1.target)
      enc encUnary :=
    binary_min_unary' (by polytime) (by polytime)
  have hclog : ComputableInPolyTime
      (fun p : LongPathInstance × ℕ =>
        Nat.clog 2 (min p.1.graph.distinctVertices.length p.1.target))
      enc encUnary :=
    binary_clog_two.comp (unary_to_binary.comp hmin)
  have hcond : ComputableInPolyTime
      (fun p : LongPathInstance × ℕ =>
        p.1.target == 0 || decide (p.1.graph.distinctVertices.length < p.1.target))
      enc encBool := by
    have _ : ComputableInPolyTime
        (fun p : LongPathInstance × ℕ =>
          decide (p.1.graph.distinctVertices.length < p.1.target))
        enc encBool :=
      binary_lt' (unary_to_binary.comp (by polytime)) (by polytime)
    polytime
  exact hcond.ite (const 0) (unary_mul' (by polytime) (unary_mul' (by polytime) hclog))

/-- `ColorCoding.anyMaskOfCard` is polynomial-time when `numSets` (`N`) and the target cardinality
`k` are encoded in unary. -/
theorem computableInPolyTime_anyMaskOfCard :
    ComputableInPolyTime
      (fun q : TableInput × ℕ => anyMaskOfCard q.1.graph q.1.colors q.2 q.1.numSets)
      (encProd encTableInput encUnary) encBool := by
  let enc := encProd encTableInput encUnary
  let encM := encProd (encProd enc encTable) encUnary
  have htab : ComputableInPolyTime
      (fun q : TableInput × ℕ => table q.1.graph (colorOf q.1.graph q.1.colors) q.1.numSets)
      enc encTable :=
    computableInPolyTime_table.comp (by polytime)
  have hpred : ComputableInPolyTime
      (fun r : ((TableInput × ℕ) × List (List ℕ)) × ℕ =>
        (r.2.bits.countP id == r.1.1.2) && !(r.1.2.getD r.2 []).isEmpty)
      encM encBool := by
    have _ : ComputableInPolyTime
        (fun r : ((TableInput × ℕ) × List (List ℕ)) × ℕ => r.2.bits.countP id)
        encM encUnary :=
      bitsCountPWithInput (natBits.comp (unary_to_binary.comp (snd _ _))) (snd _ _)
    have _ : ComputableInPolyTime
        (fun r : ((TableInput × ℕ) × List (List ℕ)) × ℕ => r.1.2.getD r.2 [])
        encM (encList encNat) :=
      (listGetD (encA := encList encNat) (encL := encTable) []).comp
        (by polytime : ComputableInPolyTime
          (fun r : ((TableInput × ℕ) × List (List ℕ)) × ℕ => (r.1.2, r.2))
          encM (encProd encTable encUnary))
    polytime
  exact anyWithEncoding (encA := encUnary) (encL := encList encUnary) hpred
    ((id' (encIn := enc)).prod htab) (range.comp (by polytime))

private theorem computableInPolyTime_randDeciderPad :
    ComputableInPolyTime randDeciderPad
      (encProd (encProd encLongPath encBits) encUnary) encBool := by
  let enc := encProd (encProd encLongPath encBits) encUnary
  let encRow := encProd enc encBits
  let kOf (p : (LongPathInstance × List Bool) × ℕ) : ℕ :=
    min p.1.1.graph.distinctVertices.length p.1.1.target
  have hmin : ComputableInPolyTime kOf enc encUnary :=
    binary_min_unary' (by polytime) (by polytime)
  have hclog : ComputableInPolyTime (fun p => Nat.clog 2 (kOf p)) enc encUnary :=
    binary_clog_two.comp (unary_to_binary.comp hmin)
  have hrows : ComputableInPolyTime
      (fun p => BitString.listRows p.2 (p.1.1.graph.vertices.length * Nat.clog 2 (kOf p)) p.1.2)
      enc (encList encBits) :=
    bitsRowsWithInput (by polytime) (unary_mul' (by polytime) hclog) (by polytime)
  have htrial : ComputableInPolyTime
      (fun q : ((LongPathInstance × List Bool) × ℕ) × List Bool =>
        singleTrial q.1.1.1 q.1.2 q.2)
      encRow encBool := by
    have _ : ComputableInPolyTime
        (fun q : ((LongPathInstance × List Bool) × ℕ) × List Bool =>
          decodeColors q.1.1.1.graph.vertices.length (Nat.clog 2 (kOf q.1)) q.2)
        encRow (encList encNat) :=
      (map (ComputableInPolyTime.bitsLsbValue .id')).comp
        (bitsRowsWithInput (by polytime) (hclog.comp (fst enc encBits)) (snd enc encBits))
    have hti : ComputableInPolyTime
        (fun q : ((LongPathInstance × List Bool) × ℕ) × List Bool =>
          (⟨q.1.1.1.graph, decodeColors q.1.1.1.graph.vertices.length (Nat.clog 2 (kOf q.1)) q.2,
            q.1.2⟩ : TableInput))
        encRow encTableInput := by
      polytime
    exact computableInPolyTime_anyMaskOfCard.comp (hti.prod (hmin.comp (fst enc encBits)))
  have hany : ComputableInPolyTime
      (fun p => (BitString.listRows p.2 (p.1.1.graph.vertices.length * Nat.clog 2 (kOf p))
        p.1.2).any fun row => singleTrial p.1.1 p.2 row)
      enc encBool :=
    anyWithEncoding (encA := encBits) (encL := encList encBits) htrial (id' (encIn := enc)) hrows
  have hlt : ComputableInPolyTime
      (fun p : (LongPathInstance × List Bool) × ℕ =>
        decide (p.1.1.graph.distinctVertices.length < p.1.1.target))
      enc encBool :=
    binary_lt' (unary_to_binary.comp (by polytime)) (by polytime)
  exact (by polytime : ComputableInPolyTime
    (fun p : (LongPathInstance × List Bool) × ℕ => p.1.1.target == 0) enc encBool).ite
      (const true) (hlt.ite_decide (const false) hany)

end PolyTimeHelpers

private theorem exists_computableInO_randCoinLength :
    ∃ C D : ℕ, ComputableInOWithOutput randCoinLength encLongPath encUnary
      (fun x => C * 2 ^ (D * randExponent x) * ((encLongPath x).length + 1) ^ D)
      (fun x => C * 2 ^ (D * randExponent x) * ((encLongPath x).length + 1) ^ D) :=
  computableInPolyTime_randCoinLengthPad.exists_computableInO_pad
    computableInPolyTime_randExponent

private theorem exists_computableInO_randDecider :
    ∃ C D : ℕ, ComputableInOWithOutput randDecider (encProd encLongPath encBits) encBool
      (fun p => C * 2 ^ (D * randExponent p.1) *
        ((encProd encLongPath encBits p).length + 1) ^ D)
      (fun p => C * 2 ^ (D * randExponent p.1) *
        ((encProd encLongPath encBits p).length + 1) ^ D) :=
  computableInPolyTime_randDeciderPad.exists_computableInO_pad
    (computableInPolyTime_randExponent.comp (ComputableInPolyTime.fst encLongPath encBits))

/-- `ColorCoding.randCoinLength` is computable in fixed-parameter tractable time (in unary) with
parameter `k`. -/
theorem computableInFPTTime_randCoinLength :
    ComputableInFPTTime randCoinLength encLongPath encUnary LongPathInstance.target := by
  obtain ⟨C, D, h⟩ := exists_computableInO_randCoinLength
  refine ComputableInOWithOutput.computableInFPTTime (F := fun k => C * 2 ^ (2 * D * k)) (c := D)
    (h.mono_le (fun x => ?_) fun x => ?_)
  all_goals
    refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C (Nat.pow_le_pow_right (by norm_num) ?_))
    simpa only [randExponent, ← Nat.mul_assoc, Nat.mul_comm D 2] using
      Nat.mul_le_mul_left (2 * D) (min_le_right x.graph.distinctVertices.length x.target)

/-- `ColorCoding.randDecider` is computable in fixed-parameter tractable time on `(x, w)` with
parameter `k = x.target`. -/
theorem computableInFPTTime_randDecider :
    ComputableInFPTTime randDecider (encProd encLongPath encBits) encBool
      (fun p => p.1.target) := by
  obtain ⟨C, D, h⟩ := exists_computableInO_randDecider
  refine ComputableInOWithOutput.computableInFPTTime (F := fun k => C * 2 ^ (2 * D * k)) (c := D)
    (h.mono_le (fun p => ?_) fun p => ?_)
  all_goals
    refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C (Nat.pow_le_pow_right (by norm_num) ?_))
    simpa only [randExponent, ← Nat.mul_assoc, Nat.mul_comm D 2] using
      Nat.mul_le_mul_left (2 * D) (min_le_right p.1.graph.distinctVertices.length p.1.target)

end ColorCoding

/-- **Randomized color coding for k-Path** [AlonYusterZwick1995] [CyganEtAl2015]:
`LongPath` is solved with one-sided `RP` error (`yesErr = 1 / 2`, `noErr = 0`; in fact
false-negative error at most `exp (-1)`) within multi-tape Turing machine time
`2 ^ (δ * k) * poly(|enc x|)` for some `δ : ℝ`. The constant `δ` is not explicit: the
`O^*((2e)^k)` RAM operation bound is not claimed for multi-tape machines. -/
theorem LongPath_solvesWithErrorInExpTime_rp :
    ∃ δ : ℝ,
      SolvesWithErrorInExpTime (PromiseProblem.ofSet LongPath) encLongPath
        ErrorModel.rp LongPathInstance.target δ := by
  obtain ⟨C₁, D₁, hℓ⟩ := ColorCoding.exists_computableInO_randCoinLength
  obtain ⟨C₂, D₂, hV⟩ := ColorCoding.exists_computableInO_randDecider
  obtain ⟨cℓ, hlen_ℓ⟩ := hℓ.length_le_time
  let D : ℕ := D₁ + D₂ + 1
  let e : ℕ := D * (D₂ + 1)
  let M : ℕ := 2 + cℓ * (C₁ + 1)
  let K : ℕ := 1 + C₁ + C₂ * M ^ D₂
  refine ⟨((2 * e : ℕ) : ℝ), e, ColorCoding.randCoinLength, ColorCoding.randDecider,
    _, _, _, _, K, hℓ, hV, fun x w hw => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · set L : ℕ := (encLongPath x).length
    set ν : ℕ := ColorCoding.randExponent x
    set P : ℕ := 2 ^ (D * ν) * (L + 1) ^ D
    have hLP : L + 1 ≤ P :=
      (Nat.le_self_pow (by omega) (L + 1)).trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
    have hP_le (d : ℕ) (hd : d ≤ D) : 2 ^ (d * ν) * (L + 1) ^ d ≤ P :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right ν hd))
        (Nat.pow_le_pow_right (Nat.succ_pos L) hd)
    have hTℓ : C₁ * 2 ^ (D₁ * ν) * (L + 1) ^ D₁ ≤ C₁ * P :=
      (Nat.mul_assoc ..).symm ▸ Nat.mul_le_mul_left C₁ (hP_le D₁ (by omega))
    have hpair_le : (encProd encLongPath encBits (x, w)).length + 1 ≤ M * P := by
      have hwP : w.length ≤ cℓ * (C₁ + 1) * P :=
        (show w.length ≤ _ by
          simpa only [encUnary_apply, List.length_replicate, ← hw] using hlen_ℓ x).trans
            ((Nat.mul_le_mul_left cℓ ((Nat.add_le_add hTℓ (by omega : 1 ≤ P)).trans_eq
              (by ring))).trans_eq (Nat.mul_assoc ..).symm)
      simp only [length_encProd, encBits_apply,
        show M * P = 2 * P + cℓ * (C₁ + 1) * P from Nat.add_mul ..]
      omega
    have hTv : C₂ * 2 ^ (D₂ * ν) * ((encProd encLongPath encBits (x, w)).length + 1) ^ D₂ ≤
        C₂ * M ^ D₂ * P ^ (D₂ + 1) := by
      calc _ ≤ C₂ * P * (M * P) ^ D₂ := Nat.mul_le_mul
              (Nat.mul_le_mul_left C₂ ((Nat.le_mul_of_pos_right _
                (Nat.pow_pos (Nat.succ_pos L))).trans (hP_le D₂ (by omega))))
              (Nat.pow_le_pow_left hpair_le D₂)
        _ = C₂ * M ^ D₂ * P ^ (D₂ + 1) := by
            rw [Nat.mul_pow, pow_succ']
            ring
    have hPtarget : P ^ (D₂ + 1) ≤ 2 ^ (2 * e * x.target) * (L + 1) ^ e := by
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, show D * ν * (D₂ + 1) = e * ν by ring]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num)
        ((Nat.mul_le_mul_left e (Nat.mul_le_mul_left 2 (min_le_right _ _))).trans_eq (by ring)))
    have hPpow : P ≤ P ^ (D₂ + 1) := Nat.le_self_pow (Nat.succ_ne_zero D₂) P
    have h1 := Nat.mul_le_mul_left C₁ hPpow
    have hK : K * P ^ (D₂ + 1) = P ^ (D₂ + 1) + C₁ * P ^ (D₂ + 1) + C₂ * M ^ D₂ * P ^ (D₂ + 1) :=
      by simp only [K, Nat.add_mul, Nat.one_mul]
    dsimp only
    rw [← Nat.cast_mul, Real.rpow_natCast]
    exact_mod_cast (by omega : _ ≤ K * P ^ (D₂ + 1)).trans
      ((Nat.mul_le_mul_left K hPtarget).trans (Nat.le_add_right _ K))
  · exact (ColorCoding.acceptCount_not_randDecider_le hx).trans
      (mul_le_mul_of_nonneg_right
        (by simpa [ErrorModel.rp, ErrorModel.oneSidedRP] using
          Real.exp_le_half_pow 1 (by norm_num : (-1 : ℝ) ≤ -(1 : ℕ)))
        (by positivity))
  · simp only [ErrorModel.rp, ErrorModel.oneSidedRP, zero_mul,
      acceptCount_eq_zero_iff.2 fun r => ColorCoding.randDecider_eq_false_of_not_mem hx _,
      Nat.cast_zero, le_refl]

end Cslib.Complexity
