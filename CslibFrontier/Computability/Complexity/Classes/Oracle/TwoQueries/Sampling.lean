/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.Refinement
public import CslibFrontier.Computability.Complexity.Classes.S2P.ZPPNP.Basic
import CslibFrontier.Computability.Complexity.Classes.NP.Closure
import CslibFrontier.Computability.Complexity.Classes.NP.Projection
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.Pad
import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.ProofSystem
import CslibFrontier.Tactic.PolyTime

/-!
# Sampling gaps from a zero-error computation

[Fortnow2026, Section 4]. A language `A` in `ZPP^NP` is decided by a polynomial-time oracle
machine that, on a random string `ρ`, outputs `A (x)` or says "don't know", and outputs `A (x)`
for at least `3/4` of the strings. The predicate "the machine outputs `b` on `ρ`" is in `P^NP`,
so by `P^NP ⊆ P^{NP[1]}` it is `p ⊕ s ∘ q` for polynomial-time `p` and `q`.

The request `q (x, ρ, b)` is *substantiated* when a satisfying assignment or a proof in a sound
proof system `E` for unsatisfiability shows its answer. The two `NP` predicates `T₀` and `T₁` say
that some `ρ` has a substantiated request with `p (x, ρ, b) ⊕ s = 1` (`s` the answer of the
oracle). Each gives the value of `A (x)`. If neither holds, every request that makes the machine
answer is neither satisfiable nor in `E`: it is a gap for `E`, and a request is such a gap for at
least `3/8` of the random strings `r = (ρ, b)`.

The requests are at least `m (|x|)` long for a prescribed polynomial `m`, where the source has
exactly length `m' (|x|)` for a polynomial `m' ≥ m`. The lower bound is the guarantee of
`exists_pad` that Corollary 9 uses (it needs `|z| ≤ m (|x|)`, at most the request length); the
exact length is not formalized.

Corollary 9 has two parts: the decoder `(x, r, z) ↦ V (q (x, r), z)` is deterministic and
polynomial-time, and it rejects every unsatisfiable `z` and accepts every satisfiable one of length
at most `m` for at least `3/8` of the random strings. `sampling_decode` is the counting part, from
the two guarantees of the decoder and the gap count; `sampling_corollary` assembles the whole
statement from `gap_decoding` and `sampling`.

## Main results

* `Cslib.Complexity.TwoQueries.exists_zpp_three_quarters`: a `ZPP^O` machine can be taken to
  answer on at least `3/4` of the random strings (the library's `ZPP^O` has only `1/2`).
* `Cslib.Complexity.TwoQueries.sampling`: **Lemma 8** of [Fortnow2026].
* `Cslib.Complexity.TwoQueries.sampling_decode`: the counting step of Corollary 9, the decoder `V`
  at a sampled request.
* `Cslib.Complexity.TwoQueries.sampling_corollary`: **Corollary 9**, with the polynomial-time
  decoder of `gap_decoding` and the request function of `sampling`.

## References

* [L. Fortnow, *If Two Queries Equal One, the Polynomial Hierarchy Collapses to One
  Query*][Fortnow2026]
-/

public section

namespace Cslib.Complexity.TwoQueries

open Cslib.Logic.PL Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

variable {α : Type} {enc : α ↪ List Bool}

/-! ### Success probability `3/4` -/

/-- Two runs of a zero-error verifier on independent halves of the random string; the second run
is used only when the first gives no answer. -/
private def twoRuns (p : Polynomial ℕ) (enc : α ↪ List Bool) (V : α × List Bool → Option Bool)
    (x : α × List Bool) : Option Bool :=
  (V (x.1, x.2.take (p.eval (enc x.1).length))).or
    (V (x.1, (x.2.drop (p.eval (enc x.1).length)).take (p.eval (enc x.1).length)))

private theorem twoRuns_polyTime {O : Set (List Bool)} {p : Polynomial ℕ}
    {V : α × List Bool → Option Bool}
    (hV : ComputableInPolyTimeWithOracle O V (encProd enc encBits) (encOption encBool)) :
    ComputableInPolyTimeWithOracle O (twoRuns p enc V) (encProd enc encBits)
      (encOption encBool) := by
  have h1 := hV.preprocess (g := fun x : α × List Bool =>
    (x.1, x.2.take (p.eval (enc x.1).length))) (by polytime)
  have h2 := hV.preprocess (g := fun x : α × List Bool =>
    (x.1, (x.2.drop (p.eval (enc x.1).length)).take (p.eval (enc x.1).length))) (by polytime)
  exact (h1.prod h2).map (g := fun t : Option Bool × Option Bool => t.1.or t.2)
    (ComputableInPolyTime.of_finite _)

/-- A string that the verifier answers on, read through `List.ofFn`. -/
private theorem sound_of_length {V : α × List Bool → Option Bool} {A : Set α} {a : α} {n : ℕ}
    (h : ∀ r : Fin n → Bool, ∀ b, V (a, List.ofFn r) = some b → (b = true ↔ a ∈ A))
    {ρ : List Bool} (hρ : ρ.length = n) {b : Bool} (hb : V (a, ρ) = some b) :
    b = true ↔ a ∈ A := by
  subst hρ
  exact h (fun i => ρ.get i) b (by rwa [List.ofFn_get])

/-- The strings on which two runs both fail are the pairs of strings on which one run fails. -/
private theorem card_failures_twoRuns (p : Polynomial ℕ) (V : α × List Bool → Option Bool)
    (a : α) (n : ℕ) (hn : n = p.eval (enc a).length) :
    (Finset.univ.filter fun r : Fin (n + n) → Bool =>
      (twoRuns p enc V (a, List.ofFn r)).isSome = false).card =
      (Finset.univ.filter fun w : Fin n → Bool => (V (a, List.ofFn w)).isSome = false).card *
        (Finset.univ.filter fun w : Fin n → Bool => (V (a, List.ofFn w)).isSome = false).card := by
  have hlen : ∀ r : Fin (n + n) → Bool, ((List.ofFn r).drop n).length = n := fun r => by
    simp
  have hfilter : (Finset.univ.filter fun r : Fin (n + n) → Bool =>
      (twoRuns p enc V (a, List.ofFn r)).isSome = false) =
      Finset.univ.filter fun r : Fin (n + n) → Bool =>
        (V (a, (List.ofFn r).take n)).isSome = false ∧
          (V (a, (List.ofFn r).drop n)).isSome = false := by
    refine Finset.filter_congr fun r _ => ?_
    simp only [twoRuns, ← hn, List.take_of_length_le (hlen r).le, Option.isSome_or,
      Bool.or_eq_false_iff]
  have h := BitString.card_filter_take_drop (Nat.le_add_right n n)
    (fun u => (V (a, u)).isSome = false) fun u => (V (a, u)).isSome = false
  rw [Nat.add_sub_cancel] at h
  rw [hfilter]
  exact h

/-- **A zero-error `ZPP^O` machine can be taken to answer on at least `3/4` of the random
strings** [Fortnow2026, proof of Lemma 8]. The library's `ZPP^O` asks for `1/2`; two runs on
independent halves of the random string fail together on at most a quarter of the strings. -/
theorem exists_zpp_three_quarters {O : Set (List Bool)} {A : Set α}
    (hA : A ∈ ZPPWithOracle O enc) :
    ∃ (p : Polynomial ℕ) (V : α × List Bool → Option Bool),
      ComputableInPolyTimeWithOracle O V (encProd enc encBits) (encOption encBool) ∧
      ∀ a, (∀ ρ : List Bool, ρ.length = p.eval (enc a).length → ∀ b, V (a, ρ) = some b →
          (b = true ↔ a ∈ A)) ∧
        3 * 2 ^ p.eval (enc a).length ≤
          4 * acceptCount (fun x => (V x).isSome) a (p.eval (enc a).length) := by
  obtain ⟨p, V, hV, hdec⟩ := hA
  refine ⟨p + p, twoRuns p enc V, twoRuns_polyTime hV, fun a => ?_⟩
  obtain ⟨hsound, hcount⟩ := hdec a
  obtain ⟨n, hn⟩ : ∃ n, n = p.eval (enc a).length := ⟨_, rfl⟩
  have hn2 : (p + p).eval (enc a).length = n + n := by rw [Polynomial.eval_add, hn]
  rw [hn2]
  rw [← hn] at hsound hcount
  refine ⟨fun ρ hρ b hb => ?_, ?_⟩
  · have h1 : (ρ.take n).length = n := by simp [hρ]
    have h2 : ((ρ.drop n).take n).length = n := by simp [hρ]
    simp only [twoRuns, ← hn] at hb
    rcases Option.or_eq_some_iff.mp hb with h | ⟨-, h⟩
    · exact sound_of_length hsound h1 h
    · exact sound_of_length hsound h2 h
  · have hfail := card_failures_twoRuns (enc := enc) p V a n hn
    have h1 := acceptCount_add_card_filter_eq_false (V := fun x => (V x).isSome) (a := a) (n := n)
    have h2 := acceptCount_add_card_filter_eq_false
      (V := fun x => (twoRuns p enc V x).isSome) (a := a) (n := n + n)
    rw [hfail] at h2
    rw [pow_add] at h2 ⊢
    generalize 2 ^ n = X at *
    generalize acceptCount (fun x => (V x).isSome) a n = S at *
    generalize acceptCount (fun x => (twoRuns p enc V x).isSome) a (n + n) = T at *
    generalize (Finset.univ.filter fun w : Fin n → Bool => (V (a, List.ofFn w)).isSome = false).card
      = F at *
    have : 2 * F ≤ X := by omega
    nlinarith


/-! ### Lemma 8 -/

local notation "𝒮" => (encCNF '' SAT : Set Str)

/-- The arguments of the predicate "the machine answers `b` on `ρ`". -/
private abbrev encArgs : (Str × Str × Bool) ↪ List Bool := encProd encBits (encProd encBits encBool)

/-- "The machine answers `b` on the random string `ρ`" is decided in polynomial time with
requests to `SAT`. -/
private theorem answers_mem_PWithOracle {V : Str × Str → Option Bool}
    (hV : ComputableInPolyTimeWithOracle 𝒮 V (encProd encBits encBits) (encOption encBool)) :
    {t : Str × Str × Bool | V (t.1, t.2.1) = some t.2.2} ∈ PWithOracle 𝒮 encArgs := by
  refine ⟨fun t => decide (V (t.1, t.2.1) = some t.2.2), ?_, fun t => ?_⟩
  · have h := hV.preprocess (input := encArgs) (g := fun t : Str × Str × Bool => (t.1, t.2.1))
      (by polytime)
    exact h.map_with (g := fun t o => decide (o = some t.2.2)) (by polytime)
  · simp


/-- The random string `r = ρ ++ [b]` read as the arguments `(x, ρ, b)`, for `ρ` of length `N`. -/
private def splitArgs (N : Polynomial ℕ) (y : Str × Str) : Str × Str × Bool :=
  (y.1, y.2.take (N.eval y.1.length), y.2.getD (N.eval y.1.length) false)

private theorem splitArgs_polyTime (N : Polynomial ℕ) :
    ComputableInPolyTime (splitArgs N) (encProd encBits encBits) encArgs := by
  have _ := unary_eval N
  unfold splitArgs
  polytime

private theorem splitArgs_append {N : Polynomial ℕ} {x ρ : Str} (hρ : ρ.length = N.eval x.length)
    (b : Bool) : splitArgs N (x, ρ ++ [b]) = (x, ρ, b) := by
  simp [splitArgs, hρ]

/-- The set of strings with a substantiated request at some random string of the right length
is in `NP`. -/
private theorem substantiated_mem_NP {E : Set Str} (hE : E ∈ NP encBits)
    {Q : Str × Str × Bool → Str} (hQpt : ComputableInPolyTime Q encArgs encBits)
    {p' : Str × Str × Bool → Bool} (hp' : ComputableInPolyTime p' encArgs encBool)
    (p : Polynomial ℕ) (b : Bool) :
    {x : Str | ∃ ρ : Str, ρ.length = p.eval x.length ∧
      ((Q (x, ρ, b) ∈ 𝒮 ∧ p' (x, ρ, b) = false) ∨ (Q (x, ρ, b) ∈ E ∧ p' (x, ρ, b) = true))} ∈
      NP encBits := by
  have hlen : {t : Str × Str | t.2.length = p.eval t.1.length} ∈ P (encProd encBits encBits) :=
    ⟨fun t => decide (t.2.length = p.eval t.1.length), by have _ := unary_eval p; polytime,
      by simp⟩
  have hp0 : {t : Str × Str | p' (t.1, t.2, b) = false} ∈ P (encProd encBits encBits) :=
    ⟨fun t => !p' (t.1, t.2, b), by polytime, by simp⟩
  have hS : {t : Str × Str | Q (t.1, t.2, b) ∈ 𝒮} ∈ NP (encProd encBits encBits) :=
    PolyTimeReducible.mem_NP ⟨fun t => Q (t.1, t.2, b), by polytime, fun _ => Iff.rfl⟩
      image_SAT_mem_NP
  have hEE : {t : Str × Str | Q (t.1, t.2, b) ∈ E} ∈ NP (encProd encBits encBits) :=
    PolyTimeReducible.mem_NP ⟨fun t => Q (t.1, t.2, b), by polytime, fun _ => Iff.rfl⟩ hE
  have hB := inter_mem_NP (P_subset_NP hlen) (ite_mem_NP hp0 hS hEE)
  have hex := mem_NP_setOf_exists_mem (enc := encBits) Decoder.bits hB p
  convert hex using 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.ite, Set.mem_union, Set.mem_sdiff,
    Bool.not_eq_false, encBits_apply]
  constructor
  · rintro ⟨ρ, hρ, h⟩
    exact ⟨ρ, hρ.le, hρ, h⟩
  · rintro ⟨ρ, -, hρ, h⟩
    exact ⟨ρ, hρ, h⟩

open Classical in
/-- If the verifier answers on at least `3/4` of the random strings and every answered string
gives a gap, the extended random strings `ρ ++ [b]` give a gap for at least `3/8` of the strings. -/
private theorem acceptCount_gap_ge {V : Str × Str → Option Bool} {p : Polynomial ℕ}
    {Q : Str × Str × Bool → Str} {E : Set Str} {x : Str}
    (hgap : ∀ ρ : Str, ρ.length = p.eval x.length → ∀ b, V (x, ρ) = some b →
      Q (x, ρ, b) ∉ 𝒮 ∧ Q (x, ρ, b) ∉ E)
    (hS : 3 * 2 ^ p.eval x.length ≤
      4 * acceptCount (fun y => (V y).isSome) x (p.eval x.length)) :
    3 * 2 ^ (p + 1).eval x.length ≤ 8 * acceptCount
      (fun y => decide (Q (splitArgs p y) ∉ 𝒮 ∧ Q (splitArgs p y) ∉ E)) x
        ((p + 1).eval x.length) := by
  let G : Str × Str → Bool := fun y =>
    decide (Q (splitArgs p y) ∉ 𝒮 ∧ Q (splitArgs p y) ∉ E)
  change 3 * 2 ^ (p + 1).eval x.length ≤ 8 * acceptCount G x ((p + 1).eval x.length)
  rw [Polynomial.eval_add, Polynomial.eval_one, acceptCount_add G x _ 1]
  have hsum : acceptCount (fun x => (V x).isSome) x (p.eval x.length) ≤
      ∑ u : Fin (p.eval x.length) → Bool,
        acceptCount (fun y => G (y.1, List.ofFn u ++ y.2)) x 1 := by
    rw [acceptCount, Finset.card_filter]
    refine Finset.sum_le_sum fun u _ => ?_
    split_ifs with hu
    · obtain ⟨b0, hb0⟩ := Option.isSome_iff_exists.mp hu
      refine acceptCount_pos_iff.mpr ⟨[b0], rfl, ?_⟩
      have h := hgap (List.ofFn u) List.length_ofFn b0 hb0
      change decide (Q (splitArgs p (x, List.ofFn u ++ [b0])) ∉ 𝒮 ∧
        Q (splitArgs p (x, List.ofFn u ++ [b0])) ∉ E) = true
      rw [splitArgs_append List.length_ofFn b0]
      exact decide_eq_true h
    · exact Nat.zero_le _
  rw [pow_succ]
  generalize 2 ^ p.eval x.length = X at *
  generalize acceptCount (fun x => (V x).isSome) x (p.eval x.length) = S at *
  generalize (∑ u : Fin (p.eval x.length) → Bool,
        acceptCount (fun y => G (y.1, List.ofFn u ++ y.2)) x 1) = C at *
  omega

open Classical in
/-- **Lemma 8 (sampling)** [Fortnow2026]. Assume `P^{NP} ⊆ P^{NP[1]}`, a sound proof system `E`
in `NP` for unsatisfiability, and `A` in `ZPP^{NP}`. For every polynomial `m` there are a
polynomial `rl`, a polynomial-time `q (x, r)`, at least `m (|x|)` long, and two `NP` predicates
`T₀`, `T₁` such that `T_b (x)` forces `A (x) = b`, and if neither holds then `q (x, r)` is a gap
for `E` (it is neither satisfiable nor in `E`) for at least `3/8` of the random strings `r` of
length `rl (|x|)`. -/
theorem sampling (HP : PNPCollapse) {E : Set Str} (hE : E ∈ NP encBits)
    (hEs : ∀ u ∈ E, u ∉ 𝒮) {A : Set Str} (hA : A ∈ ZPPNP encBits) (m : Polynomial ℕ) :
    ∃ (rl : Polynomial ℕ) (q : Str × Str → Str) (T : Bool → Set Str),
      ComputableInPolyTime q (encProd encBits encBits) encBits ∧
      (∀ x r, m.eval x.length ≤ (q (x, r)).length) ∧
      (∀ b, T b ∈ NP encBits) ∧
      (∀ b x, x ∈ T b → (x ∈ A ↔ b = true)) ∧
      ∀ x, x ∉ T false → x ∉ T true →
        3 * 2 ^ rl.eval x.length ≤
          8 * acceptCount (fun y => decide (q y ∉ 𝒮 ∧ q y ∉ E)) x (rl.eval x.length) := by
  rw [ZPPNP_eq_ZPPWithOracle_image_SAT] at hA
  obtain ⟨p, V, hV, hspec⟩ := exists_zpp_three_quarters hA
  obtain ⟨p', q', hp', hq', hxor⟩ := HP.exists_xor_form (enc := encArgs)
    (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits Decoder.bool))
    (answers_mem_PWithOracle hV)
  have hm : ComputableInPolyTime (fun a : Str × Str × Bool => m.eval a.1.length) encArgs
      encUnary := by
    have _ := unary_eval m
    polytime
  obtain ⟨pd, hpd, hpdS, hpdlen⟩ := exists_pad hm
  obtain ⟨Q, hQpt, hQS, hQlen⟩ : ∃ Q : Str × Str × Bool → Str, ComputableInPolyTime Q encArgs
      encBits ∧ (∀ a, Q a ∈ 𝒮 ↔ q' a ∈ 𝒮) ∧ ∀ a, m.eval a.1.length ≤ (Q a).length :=
    ⟨fun a => pd (a, q' a), by polytime, fun a => hpdS a (q' a), fun a => hpdlen a (q' a)⟩
  have hkey : ∀ a : Str × Str × Bool, V (a.1, a.2.1) = some a.2.2 ↔
      xor (p' a) (decide (Q a ∈ 𝒮)) = true := fun a => by
    rw [decide_eq_decide.mpr (hQS a)]
    exact hxor a
  let T : Bool → Set Str := fun b => {x | ∃ ρ : Str, ρ.length = p.eval x.length ∧
    ((Q (x, ρ, b) ∈ 𝒮 ∧ p' (x, ρ, b) = false) ∨ (Q (x, ρ, b) ∈ E ∧ p' (x, ρ, b) = true))}
  have hTNP : ∀ b, T b ∈ NP encBits := substantiated_mem_NP hE hQpt hp' p
  have hsp := splitArgs_polyTime p
  refine ⟨p + 1, fun y => Q (splitArgs p y), T, by polytime,
    fun x r => hQlen (splitArgs p (x, r)), hTNP, fun b x ⟨ρ, hρ, h⟩ => ?_, fun x h0 h1 => ?_⟩
  · have hV : V (x, ρ) = some b := by
      refine (hkey (x, ρ, b)).mpr ?_
      rcases h with ⟨hs, hp0⟩ | ⟨hE', hp1⟩
      · rw [hp0, decide_eq_true hs]
        rfl
      · rw [hp1, decide_eq_false fun hs => hEs _ hE' hs]
        rfl
    exact ((hspec x).1 ρ hρ b hV).symm
  · have hgap : ∀ ρ : Str, ρ.length = p.eval x.length → ∀ b, V (x, ρ) = some b →
        Q (x, ρ, b) ∉ 𝒮 ∧ Q (x, ρ, b) ∉ E := by
      intro ρ hρ b hVρ
      have hx := (hkey (x, ρ, b)).mp hVρ
      have hTb : x ∉ T b := by cases b <;> assumption
      constructor
      · intro hs
        apply hTb
        refine ⟨ρ, hρ, Or.inl ⟨hs, ?_⟩⟩
        rw [decide_eq_true hs] at hx
        revert hx
        cases p' (x, ρ, b) <;> decide
      · intro hE'
        apply hTb
        refine ⟨ρ, hρ, Or.inr ⟨hE', ?_⟩⟩
        rw [decide_eq_false fun hs => hEs _ hE' hs] at hx
        revert hx
        cases p' (x, ρ, b) <;> decide
    have hS := (hspec x).2
    simp only [encBits_apply] at hS
    exact acceptCount_gap_ge hgap hS

open Classical in
/-- The counting step of **Corollary 9** [Fortnow2026]. Let `V` accept only satisfiable strings and
be right on strings no longer than a gap of `E`. At an instance whose sampled requests are at least
`m` long and are gaps for at least `3/8` of the random strings, a string `z` of length at most `m`
is never accepted when it is unsatisfiable, and is accepted for at least `3/8` of the random
strings when it is satisfiable. -/
theorem sampling_decode {E : Set Str} {V : Str × Str → Bool}
    (hVs : ∀ u z, V (u, z) = true → z ∈ 𝒮)
    (hVc : ∀ u z, u ∉ 𝒮 → u ∉ E → z.length ≤ u.length → (V (u, z) = true ↔ z ∈ 𝒮))
    {q : Str × Str → Str} {m rl : ℕ} {x : Str} (hq : ∀ r, m ≤ (q (x, r)).length)
    (hgap : 3 * 2 ^ rl ≤ 8 * acceptCount (fun y => decide (q y ∉ 𝒮 ∧ q y ∉ E)) x rl)
    {z : Str} (hz : z.length ≤ m) :
    (z ∉ 𝒮 → ∀ r, V (q (x, r), z) = false) ∧
      (z ∈ 𝒮 → 3 * 2 ^ rl ≤ 8 * acceptCount (fun y => V (q y, z)) x rl) := by
  refine ⟨fun hzS r => ?_, fun hzS => hgap.trans (Nat.mul_le_mul_left 8
    (Finset.card_le_card fun w hw => ?_))⟩
  · by_contra h
    exact hzS (hVs _ _ (by simpa using h))
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hw ⊢
    exact (hVc _ _ hw.1 hw.2 (hz.trans (hq _))).mpr hzS

/-- **Corollary 9** [Fortnow2026]. Assume `P^{NP} ⊆ P^{NP[1]}` (which gives
`P^{NP[2]} ⊆ P^{NP[1]}`), and let `A` be in `ZPP^{NP}`. For every polynomial `m` there are the
polynomial-time decoder `V` of `gap_decoding`, a polynomial `rl`, a polynomial-time request
function `q` and `NP` predicates `T₀`, `T₁` as in `sampling`, such that the function
`(x, r, z) ↦ V (q (x, r), z)` is computable in polynomial time, and, at every `x` where neither
`T_b (x)` holds, for every string `z` of length at most `m (|x|)` the decoder rejects `z` at every
random string `r` if `z` is unsatisfiable, and accepts it for at least `3/8` of the random strings
of length `rl (|x|)` if `z` is satisfiable. -/
theorem sampling_corollary (HP : PNPCollapse) {A : Set Str}
    (hA : A ∈ ZPPNP encBits) (m : Polynomial ℕ) :
    ∃ (V : Str × Str → Bool) (rl : Polynomial ℕ) (q : Str × Str → Str) (T : Bool → Set Str),
      ComputableInPolyTime V (encProd encBits encBits) encBool ∧
      ComputableInPolyTime q (encProd encBits encBits) encBits ∧
      ComputableInPolyTime (fun t : Str × Str × Str => V (q (t.1, t.2.1), t.2.2))
        (encProd encBits (encProd encBits encBits)) encBool ∧
      (∀ b, T b ∈ NP encBits) ∧ (∀ b x, x ∈ T b → (x ∈ A ↔ b = true)) ∧
      ∀ x, x ∉ T false → x ∉ T true → ∀ z : Str, z.length ≤ m.eval x.length →
        (z ∉ 𝒮 → ∀ r, V (q (x, r), z) = false) ∧
        (z ∈ 𝒮 → 3 * 2 ^ rl.eval x.length ≤
          8 * acceptCount (fun y => V (q y, z)) x (rl.eval x.length)) := by
  obtain ⟨E, V, hE, hEs, hV, hVs, hVc⟩ := gap_decoding HP.twoQueryHypothesis
  obtain ⟨rl, q, T, hq, hqlen, hT, hTA, hsamp⟩ := sampling HP hE hEs hA m
  refine ⟨V, rl, q, T, hV, hq, by polytime, hT, hTA, fun x hx0 hx1 z hz => ?_⟩
  exact sampling_decode hVs hVc (fun r => hqlen x r) (hsamp x hx0 hx1) hz

end Cslib.Complexity.TwoQueries
