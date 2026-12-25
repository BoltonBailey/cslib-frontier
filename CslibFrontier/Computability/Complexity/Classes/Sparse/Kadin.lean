/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.BoundedQuery
public import CslibFrontier.Computability.Complexity.Classes.PH
public import CslibFrontier.Computability.Complexity.Classes.Sparse.Turing
public import CslibFrontier.Languages.Probabilistic.Iteration
import CslibFrontier.Computability.Complexity.Classes.NP.Image
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.Classes.Oracle.ListOracle
import CslibFrontier.Computability.Complexity.Classes.Oracle.Lowness
import CslibFrontier.Computability.Complexity.Classes.PH.OracleNP
import CslibFrontier.Computability.Complexity.Classes.PH.Projection
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Foundations.Data.List.SumBounds
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Log
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import Cslib.Foundations.Data.Polynomial.Monotone

/-!
# Kadin's theorem: sparse `NP` oracles and `PH = P^{NP[O(log n)]}`

If `S` is a sparse set in `NP` (`S ∈ SPARSE encBits`, `S ∈ NP encBits`) and `coNP ⊆ NP^S`
(equivalently `UNSAT ∈ NP^S`, where `UNSAT = SATᶜ`), then the polynomial hierarchy collapses to
`P^{NP[O(log n)]}` (`Cslib.Complexity.PH_eq_PNPLog_of_sparse_of_UNSAT_mem_NPWithOracle`,
`Cslib.Complexity.PH_eq_PNPLog_of_sparse_of_coNP_subset_NPWithOracle`) [Kadin, §5.4, Theorem 5.12,
pp. 56–57][Kadin1988Thesis] (see also [Kadin][Kadin1989]). In particular, if `NP` has a sparse
polynomial-time Turing-complete set (`SAT ∈ P^S`), then `PH = P^{NP[O(log n)]}`
(`Cslib.Complexity.PH_subset_PNPLog_of_sparse`, `Cslib.Complexity.PH_eq_PNPLog_of_sparse`)
[Kadin, §5.4, Theorem 5.12, pp. 56–57][Kadin1988Thesis] ([Kadin][Kadin1989];
[Hemaspaandra and Ogihara, Theorem 1.14][HemaspaandraOgihara2002]).

The proof factors cleanly into two modular inclusions via the census argument of
[Kadin, §5.4, pp. 56–57][Kadin1988Thesis] (and historically [Kadin][Kadin1989] and
[Hemaspaandra and Ogihara, Theorem 1.14][HemaspaandraOgihara2002]). The
census of `S` up to length `m` is the number of members of `S` of length at most `m`; it is
polynomial in `m` because `S` is sparse.

* **`NP^S ⊆ P^{NP[O(log n)]}` for every sparse `S ∈ NP`**
  (`Cslib.Complexity.NPWithOracle_subset_PNPLog_of_sparse`): with `S ∈ NP`, "the census is at
  least `k`" is a problem in `NP` (guess `k` distinct short members with their certificates).
  Binary search finds the exact census with `O(log n)` requests. Given the exact census `k`, any
  list of `k` distinct short members of `S` lists them all
  (`Cslib.BitString.mem_iff_of_length_eq_length_shortMembers`), so it can replace the oracle `S`
  in an `NP^S` verifier (`Cslib.Complexity.ComputableInPolyTimeWithOracle.exists_listOracle_bool`).
  One more `NP` request guesses the list together with the `NP^S` witness and simulates the
  verifier offline.
* **`Σ₂ ⊆ NP^S` whenever `coNP ⊆ NP^S`**
  (`Cslib.Complexity.SigmaP_two_subset_NPWithOracle_of_coNP_subset`): a `Σ₂` language projects a
  `Π₁ = coNP ⊆ NP^S` predicate along a first witness `w` of polynomial length, which merges with
  the `NP^S` certificate into a single witness block.

Combining the two inclusions yields `Σ₂ ⊆ P^{NP[O(log n)]}` for every instance encoding. Because
`P^{NP[O(log n)]}` is closed under complement (`Cslib.Complexity.compl_mem_PNPLog`) and lies in
`Σ₂ ∩ Π₂` (`Cslib.Complexity.PNPLog_subset_SigmaP_two_inter_PiP_two`), this immediately forces
`Π₂ ⊆ P^{NP[O(log n)]} ⊆ Σ₂`, whence `PH = Σ₂ = P^{NP[O(log n)]}`
(`Cslib.Complexity.PH_eq_SigmaP_of_PiP_subset_SigmaP`), without needing Karp–Lipton. The sparse
Turing-complete case (`SAT ∈ P^S`) follows as a corollary since `P^S` is closed under complement
and contained in `NP^S`, giving `UNSAT = SATᶜ ∈ NP^S`.

Through `Cslib.Complexity.CookLevin.UNSAT_coNPComplete` and `Cslib.Complexity.cnfDecoder`, the
hypotheses `UNSAT ∈ NPWithOracle S encCNF`, `coNP encBits ⊆ NPWithOracle S encBits`, and
`∀ encB, coNP encB ⊆ NPWithOracle S encB` are all equivalent
(`Cslib.Complexity.UNSAT_mem_NPWithOracle_iff_forall_coNP_subset`,
`Cslib.Complexity.coNP_encBits_subset_NPWithOracle_iff_UNSAT`).

The algorithm (`Cslib.Complexity.KadinCensus.program`) runs `⌈log₂ (N + 1)⌉` rounds of binary
search (`Cslib.Complexity.KadinCensus.searchStepProgram`) on an interval containing the census,
where `N` is the polynomial census bound, each round making one request to the encodings of the
satisfiable formulas through the Cook–Levin reduction, and then makes one last request. The loop
is certified by `Cslib.Probability.IsOraclePPTOn.iterateWith_spec`; every reachable interval lies
in `[0, N]`.

## Main definitions

* `Cslib.Complexity.KadinCensus.language`: the `NP` problem asked by the algorithm, on triples
  `(a, k, finalQuery)`: `k` distinct short members of `S` exist, and if `finalQuery`, they also
  witness a `false` evaluation of `G` on some word `w` of length `p |enc a|`.
* `Cslib.Complexity.KadinCensus.searchStep`: one round of binary search for a threshold.
* `Cslib.Complexity.KadinCensus.searchStepProgram`, `Cslib.Complexity.KadinCensus.program`: the
  oracle programs.

## Main results

* `Cslib.Complexity.KadinCensus.mem_language_false_iff`,
  `Cslib.Complexity.KadinCensus.mem_language_census_true_iff`: the meaning of the requests.
* `Cslib.Complexity.KadinCensus.language_mem_NP`: the requests form a problem in `NP`.
* `Cslib.Complexity.KadinCensus.fst_iterate_searchStep`: binary search finds the threshold.
* `Cslib.Complexity.KadinCensus.length_queriesWith_program_le`,
  `Cslib.Complexity.KadinCensus.isOraclePPTOn_program`: the algorithm makes one request per round
  plus one, and is strict oracle PPT.
* `Cslib.Complexity.UNSAT_mem_NPWithOracle_iff_forall_coNP_subset`,
  `Cslib.Complexity.coNP_encBits_subset_NPWithOracle_iff_UNSAT`: equivalence of `coNP ⊆ NP^S`
  forms.
* `Cslib.Complexity.NPWithOracle_subset_PNPLog_of_sparse`: `NP^S ⊆ P^{NP[O(log n)]}` for every
  sparse `S ∈ NP`.
* `Cslib.Complexity.SigmaP_two_subset_NPWithOracle_of_coNP_subset`: `Σ₂ ⊆ NP^S` whenever
  `coNP ⊆ NP^S`.
* `Cslib.Complexity.PH_eq_PNPLog_of_sparse_of_UNSAT_mem_NPWithOracle`,
  `Cslib.Complexity.PH_eq_PNPLog_of_sparse_of_coNP_subset_NPWithOracle`: **Kadin's stronger
  theorem**, `PH = P^{NP[O(log n)]}` for sparse `S ∈ NP` with `coNP ⊆ NP^S` (or `UNSAT = SATᶜ ∈
  NP^S`).
* `Cslib.Complexity.SigmaP_two_subset_PNPLog_of_sparse`: `Σ₂ ⊆ P^{NP[O(log n)]}` for a sparse
  Turing-complete set.
* `Cslib.Complexity.PH_subset_PNPLog_of_sparse`: **Kadin's theorem**, `PH ⊆ P^{NP[O(log n)]}`.
* `Cslib.Complexity.PH_eq_PNPLog_of_sparse`: Kadin's theorem as `PH = P^{NP[O(log n)]}`.

## References

* [J. Kadin, *Restricted Turing Reducibilities and the Structure of the Polynomial Time Hierarchy*,
  Cornell CS Technical Report TR88-900 (March 1988), §5.4, Theorem 5.12, pp. 56–57][Kadin1988Thesis]
* [J. Kadin, *P^{NP[O(log n)]} and sparse Turing-complete sets for NP*][Kadin1989]
* [L. A. Hemaspaandra, M. Ogihara, *The Complexity Theory Companion*][HemaspaandraOgihara2002]
-/

@[expose] public section

namespace Cslib.Complexity

open Turing.MultiTapeTM BitString

variable {α : Type} {S : Set (List Bool)}

/-! ### The requests -/

namespace KadinCensus

variable (S) (enc : α ↪ List Bool) (m p : Polynomial ℕ)
  (G : (α × List Bool) × List (List Bool) → Bool)

/-- A guess for the request `(a, k, finalQuery)`: `ℓ` lists `k` distinct members of `S` of length
at most `m |enc a|`, and if `finalQuery`, some word `w` of length `p |enc a|` has
`G ((a, w), ℓ) = false`. -/
def Guess : α × ℕ × Bool → List (List Bool) → Prop
  | (a, k, finalQuery), ℓ =>
    ℓ.Nodup ∧ ℓ.length = k ∧ (∀ s ∈ ℓ, s ∈ S ∧ s.length ≤ m.eval (enc a).length) ∧
      (finalQuery = true →
        ∃ w : List Bool, w.length = p.eval (enc a).length ∧ G ((a, w), ℓ) = false)

/-- The requests that have a guess. -/
def language : Set (α × ℕ × Bool) := {x | ∃ ℓ, Guess S enc m p G x ℓ}

/-- The census of `S` up to the length `m |enc a|`. -/
noncomputable def census (a : α) : ℕ := (shortMembers S (m.eval (enc a).length)).length

variable {S enc m p G}

/-- **A request with `finalQuery = false` asks whether the census is at least `k`.** -/
theorem mem_language_false_iff {a : α} {k : ℕ} :
    (a, k, false) ∈ language S enc m p G ↔ k ≤ census S enc m a := by
  constructor
  · rintro ⟨ℓ, hnd, rfl, hmem, -⟩
    exact length_le_length_shortMembers hnd hmem
  · exact fun hk => ⟨(shortMembers S (m.eval (enc a).length)).take k,
      (nodup_shortMembers _ _).sublist (List.take_sublist _ _),
      List.length_take.trans (Nat.min_eq_left hk),
      fun _ hs => mem_shortMembers.mp (List.mem_of_mem_take hs),
      fun h => absurd h Bool.false_ne_true⟩

/-- **At the exact census, a request with `finalQuery = true` asks for the first quantifier.**
If `G` computes `g` whenever its list agrees with `S` on the words of length at most `m |enc a|`,
the request `(a, census, true)` asks whether some `w` of length `p |enc a|` has
`g (a, w) = false`. -/
theorem mem_language_census_true_iff {a : α} {g : α × List Bool → Bool}
    (hG : ∀ w ℓ, w.length = p.eval (enc a).length →
      (∀ s : List Bool, s.length ≤ m.eval (enc a).length → (s ∈ ℓ ↔ s ∈ S)) →
        G ((a, w), ℓ) = g (a, w)) :
    (a, census S enc m a, true) ∈ language S enc m p G ↔
      ∃ w : List Bool, w.length = p.eval (enc a).length ∧ g (a, w) = false := by
  constructor
  · rintro ⟨ℓ, hnd, hlen, hmem, hw⟩
    obtain ⟨w, hwlen, hGw⟩ := hw rfl
    exact ⟨w, hwlen, (hG w ℓ hwlen fun s hs =>
      mem_iff_of_length_eq_length_shortMembers hnd hmem hlen hs) ▸ hGw⟩
  · rintro ⟨w, hwlen, hgw⟩
    refine ⟨shortMembers S (m.eval (enc a).length), nodup_shortMembers _ _, rfl,
      fun s hs => mem_shortMembers.mp hs, fun _ => ⟨w, hwlen, ?_⟩⟩
    rwa [hG w _ hwlen fun s hs => by simp only [mem_shortMembers, hs, and_true]]

/-! ### The requests are in `NP` -/

variable (enc m p G) in
/-- The check of a witness `(pairs, witness)` for the request `(a, k, finalQuery)`: the first
components of `pairs` are `k` distinct words of length at most `m |enc a|`, each with an accepted
certificate of the verifier `VS` of `S`, and if `finalQuery`, `witness` has length `p |enc a|` and
`G ((a, witness), ℓ) = false` for the list `ℓ` of the guessed words. -/
def check (VS : List Bool × List Bool → Bool) (pS : Polynomial ℕ) :
    (α × ℕ × Bool) × (List (List Bool × List Bool) × List Bool) → Bool
  | ((a, k, finalQuery), (pairs, witness)) =>
    !((pairs.map Prod.fst).any fun s =>
        decide (1 < (pairs.map Prod.fst).countP fun t => decide (t = s))) &&
      decide ((pairs.map Prod.fst).length = k) &&
      !(pairs.any fun sc => !(decide (sc.1.length ≤ m.eval (enc a).length) &&
        decide (sc.2.length = pS.eval sc.1.length) && VS sc)) &&
      (!finalQuery || (decide (witness.length = p.eval (enc a).length) &&
        !G ((a, witness), pairs.map Prod.fst)))

theorem check_eq_true_iff {VS : List Bool × List Bool → Bool} {pS : Polynomial ℕ} {a : α}
    {k : ℕ} {finalQuery : Bool} {pairs : List (List Bool × List Bool)} {witness : List Bool} :
    check enc m p G VS pS ((a, k, finalQuery), (pairs, witness)) = true ↔
      (pairs.map Prod.fst).Nodup ∧ (pairs.map Prod.fst).length = k ∧
        (∀ sc ∈ pairs, sc.1.length ≤ m.eval (enc a).length ∧
          sc.2.length = pS.eval sc.1.length ∧ VS sc = true) ∧
        (finalQuery = true → witness.length = p.eval (enc a).length ∧
          G ((a, witness), pairs.map Prod.fst) = false) := by
  rw [check, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    List.not_any_one_lt_countP_iff_nodup, and_assoc, and_assoc]
  refine and_congr Iff.rfl (and_congr decide_eq_true_iff (and_congr ?_ ?_))
  · simp [List.any_eq_false, and_assoc]
  · cases finalQuery <;> simp

/-- The witnesses: the certificates of `S` are read by its verifier `VS`. -/
theorem language_eq_setOf_check {VS : List Bool × List Bool → Bool} {pS : Polynomial ℕ}
    (hSV : ∀ a, a ∈ S ↔ ∃ w : List Bool, w.length = pS.eval (encBits a).length ∧ VS (a, w) = true) :
    language S enc m p G = {x | ∃ y, check enc m p G VS pS (x, y) = true} := by
  classical
  ext ⟨a, k, finalQuery⟩
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ℓ, hnd, hlen, hmem, hw⟩
    have hcert (s : List Bool) (hs : s ∈ S) :
        ∃ c, c.length = pS.eval s.length ∧ VS (s, c) = true := (hSV s).1 hs
    let cert : List Bool → List Bool := fun s => if hs : s ∈ S then (hcert s hs).choose else []
    have hmap : (ℓ.map fun s => (s, cert s)).map Prod.fst = ℓ := by
      simp [List.map_map, Function.comp_def]
    refine ⟨(ℓ.map fun s => (s, cert s),
      if h : finalQuery = true then (hw h).choose else []), check_eq_true_iff.mpr
      ⟨by rwa [hmap], by rwa [hmap], fun sc hsc => ?_,
        fun h => by simpa only [h, ↓reduceDIte, hmap] using (hw h).choose_spec⟩⟩
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hsc
    simp only [cert, (hmem s hs).1, ↓reduceDIte]
    exact ⟨(hmem s hs).2, (hcert s (hmem s hs).1).choose_spec⟩
  · rintro ⟨⟨pairs, w⟩, hy⟩
    obtain ⟨hnd, hlen, hpairs, hw⟩ := check_eq_true_iff.mp hy
    refine ⟨pairs.map Prod.fst, hnd, hlen, fun s hs => ?_, fun h => ⟨w, hw h⟩⟩
    obtain ⟨sc, hsc, rfl⟩ := List.mem_map.mp hs
    exact ⟨(hSV sc.1).2 ⟨sc.2, (hpairs sc hsc).2⟩, (hpairs sc hsc).1⟩

/-- The check of a witness is polynomial-time. -/
theorem computableInPolyTime_check {VS : List Bool × List Bool → Bool} {pS : Polynomial ℕ}
    (hVS : ComputableInPolyTime VS (encProd encBits encBits) encBool)
    (hG : ComputableInPolyTime G (encProd (encProd enc encBits) (encList encBits)) encBool) :
    ComputableInPolyTime (check enc m p G VS pS)
      (encProd (encProd enc (encProd encUnary encBool))
        (encProd (encList (encProd encBits encBits)) encBits)) encBool := by
  realize_ppt [check]

/-- **The requests form a problem in `NP`** when `S` is a sparse problem in `NP` and `G` is
polynomial-time: a witness lists the guessed members with their certificates, and the word `w`.
Its length is polynomial because the census of `S` is. -/
theorem language_mem_NP (hS : S ∈ NP encBits) (hsparse : S ∈ SPARSE encBits)
    (hG : ComputableInPolyTime G (encProd (encProd enc encBits) (encList encBits)) encBool) :
    language S enc m p G ∈ NP (encProd enc (encProd encUnary encBool)) := by
  obtain ⟨pS, VS, hVS, hSV⟩ := mem_NP.mp hS
  obtain ⟨c, d, hcensus⟩ := exists_length_shortMembers_le hsparse
  rw [language_eq_setOf_check hSV]
  refine mem_NP_of_witness
    (p := 2 * (Polynomial.C c * (m + 1) ^ d * (4 * m + 2 * pS.comp m + 3)) + 1 + p)
    (Decoder.pair (Decoder.list (Decoder.pair .bits .bits)) .bits)
    (computableInPolyTime_check hVS hG) (fun _ _ => Iff.rfl) fun x y hy => ?_
  obtain ⟨a, k, finalQuery⟩ := x
  obtain ⟨pairs, w⟩ := y
  obtain ⟨hnd, hlen, hpairs, hw⟩ := check_eq_true_iff.mp hy
  set n := (enc a).length
  refine ⟨(pairs, if finalQuery = true then w else []), check_eq_true_iff.mpr
    ⟨hnd, hlen, hpairs, fun h => by simpa only [h, ↓reduceIte] using hw h⟩, ?_⟩
  -- the guessed words are distinct short members of `S`, so there are at most census many
  have hcount : pairs.length ≤ c * (m.eval n + 1) ^ d := by
    rw [← List.length_map Prod.fst]
    refine (length_le_length_shortMembers (S := S) (n := m.eval n) hnd fun s hs => ?_).trans
      (hcensus _)
    obtain ⟨sc, hsc, rfl⟩ := List.mem_map.mp hs
    exact ⟨(hSV sc.1).2 ⟨sc.2, (hpairs sc hsc).2⟩, (hpairs sc hsc).1⟩
  have hpair (sc : List Bool × List Bool) (hsc : sc ∈ pairs) :
      2 * (encProd encBits encBits sc).length + 1 ≤
        4 * m.eval n + 2 * pS.eval (m.eval n) + 3 := by
    obtain ⟨hlenS, hc, -⟩ := hpairs sc hsc
    have hpS : pS.eval sc.1.length ≤ pS.eval (m.eval n) := pS.eval_mono hlenS
    enc_len [hc]
  have hlist : (encList (encProd encBits encBits) pairs).length ≤
      c * (m.eval n + 1) ^ d * (4 * m.eval n + 2 * pS.eval (m.eval n) + 3) := by
    rw [length_encList]
    exact (List.sum_map_le_length_mul hpair).trans (Nat.mul_le_mul_right _ hcount)
  have hword : (if finalQuery = true then w else []).length ≤ p.eval n := by
    split_ifs with h
    exacts [(hw h).1.le, Nat.zero_le _]
  have hn : n ≤ (encProd enc (encProd encUnary encBool) (a, k, finalQuery)).length :=
    length_le_encProd_left enc (encProd encUnary encBool) (a, k, finalQuery)
  refine le_trans ?_ (Polynomial.eval_mono _ hn)
  rw [length_encProd, encBits_apply]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_one, Polynomial.eval_comp, Polynomial.eval_ofNat]
  omega

/-! ### Binary search with one request per round -/

/-- One round of binary search on the interval `(lo, hi)`: if `lo < hi`, test the midpoint
`mid = ⌈(lo + hi) / 2⌉` with `P` and keep `(mid, hi)` or `(lo, mid - 1)`. -/
def searchStep (P : ℕ → Bool) (st : ℕ × ℕ) : ℕ × ℕ :=
  if st.1 < st.2 then
    if P ((st.1 + st.2 + 1) / 2) then ((st.1 + st.2 + 1) / 2, st.2)
    else (st.1, (st.1 + st.2 + 1) / 2 - 1)
  else st

/-- A round keeps the threshold `C` of `P k = (k ≤ C)` inside the interval and halves it. -/
theorem searchStep_spec {C : ℕ} {st : ℕ × ℕ} (h₁ : st.1 ≤ C) (h₂ : C ≤ st.2) :
    (searchStep (fun k => decide (k ≤ C)) st).1 ≤ C ∧
      C ≤ (searchStep (fun k => decide (k ≤ C)) st).2 ∧
      (searchStep (fun k => decide (k ≤ C)) st).2 - (searchStep (fun k => decide (k ≤ C)) st).1 ≤
        (st.2 - st.1) / 2 := by
  unfold searchStep
  split_ifs with h h' <;> (try simp only [decide_eq_true_eq] at h') <;> omega

/-- After `i` rounds from `(0, N)` the interval contains `C` and has length at most `N / 2 ^ i`. -/
theorem iterate_searchStep_spec {C N : ℕ} (hC : C ≤ N) (i : ℕ) :
    ((searchStep (fun k => decide (k ≤ C)))^[i] (0, N)).1 ≤ C ∧
      C ≤ ((searchStep (fun k => decide (k ≤ C)))^[i] (0, N)).2 ∧
      ((searchStep (fun k => decide (k ≤ C)))^[i] (0, N)).2 -
        ((searchStep (fun k => decide (k ≤ C)))^[i] (0, N)).1 ≤ N / 2 ^ i := by
  induction i with
  | zero => exact ⟨Nat.zero_le _, hC, by simp⟩
  | succ i ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih
    obtain ⟨h₁', h₂', h₃'⟩ := searchStep_spec h₁ h₂
    rw [Function.iterate_succ_apply']
    refine ⟨h₁', h₂', h₃'.trans ?_⟩
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
    exact Nat.div_le_div_right h₃

/-- **Binary search finds the threshold** after `count` rounds when `N < 2 ^ count`. -/
theorem fst_iterate_searchStep {C N count : ℕ} (hC : C ≤ N) (hcount : N < 2 ^ count) :
    ((searchStep (fun k => decide (k ≤ C)))^[count] (0, N)).1 = C := by
  obtain ⟨h₁, h₂, h₃⟩ := iterate_searchStep_spec hC count
  rw [Nat.div_eq_of_lt hcount] at h₃
  omega

/-- One round against an oracle: the midpoint `k` is tested by one request for `req (a, k)`. -/
def searchStepProgram (req : α × ℕ → List Bool) (a : α) (st : ℕ × ℕ) :
    WordQueryComp Unit (ℕ × ℕ) :=
  if st.1 < st.2 then
    (fun b => if b then ((st.1 + st.2 + 1) / 2, st.2) else (st.1, (st.1 + st.2 + 1) / 2 - 1)) <$>
      queryBit (req (a, (st.1 + st.2 + 1) / 2))
  else pure st

open Classical in
theorem interpret_searchStepProgram (A : Set (List Bool)) (req : α × ℕ → List Bool) (a : α)
    (st : ℕ × ℕ) :
    OracleComp.interpret (m := Id) (languageOracle A) (searchStepProgram req a st) =
      searchStep (fun k => decide (req (a, k) ∈ A)) st := by
  unfold searchStepProgram searchStep
  by_cases h : st.1 < st.2 <;>
    simp only [h, ↓reduceIte, OracleComp.interpret_map, interpret_queryBit] <;> rfl

/-- A round makes at most one request. -/
theorem length_queriesWith_searchStepProgram_le (answer : Unit × List Bool → List Bool)
    (req : α × ℕ → List Bool) (a : α) (st : ℕ × ℕ) :
    (OracleComp.queriesWith answer (searchStepProgram req a st)).length ≤ 1 := by
  unfold searchStepProgram
  split_ifs <;> simp

/-- The algorithm: `count a` rounds of binary search from `(0, N a)` with the requests `req`,
then one request `fin (a, lo)` at the threshold found. -/
def program (req fin : α × ℕ → List Bool) (N count : α → ℕ) (a : α) : WordQueryComp Unit Bool := do
  let st ← OracleComp.iterate (count a) (searchStepProgram req a) (0, N a)
  queryBit (fin (a, st.1))

open Classical in
theorem interpret_program (A : Set (List Bool)) (req fin : α × ℕ → List Bool) (N count : α → ℕ)
    (a : α) :
    OracleComp.interpret (m := Id) (languageOracle A) (program req fin N count a) =
      decide (fin (a, ((searchStep fun k => decide (req (a, k) ∈ A))^[count a] (0, N a)).1) ∈
        A) := by
  rw [program, OracleComp.interpret_bind, OracleComp.interpret_id_iterate]
  simp only [interpret_searchStepProgram]
  exact interpret_queryBit A _

/-- The algorithm makes at most `count a + 1` requests. -/
theorem length_queriesWith_program_le (answer : Unit × List Bool → List Bool)
    (req fin : α × ℕ → List Bool) (N count : α → ℕ) (a : α) :
    (OracleComp.queriesWith answer (program req fin N count a)).length ≤ count a + 1 := by
  rw [program, OracleComp.queriesWith_bind, List.length_append, queriesWith_queryBit,
    List.length_singleton]
  exact Nat.add_le_add_right ((OracleComp.length_queriesWith_iterate_le answer
    (length_queriesWith_searchStepProgram_le answer req a) _ _).trans (Nat.mul_one _).le) 1

open Probability in
/-- **The algorithm is strict oracle PPT** when the requests, the bound `N` and the count are
polynomial-time. Every reachable interval lies within `[0, N a]`. -/
theorem isOraclePPTOn_program {enc : α ↪ List Bool} {req fin : α × ℕ → List Bool}
    {N count : α → ℕ} (hreq : ComputableInPolyTime req (encProd enc encUnary) encBits)
    (hfin : ComputableInPolyTime fin (encProd enc encUnary) encBits)
    (hN : ComputableInPolyTime N enc encUnary) (hcount : ComputableInPolyTime count enc encUnary) :
    IsOraclePPTOn enc encBool
      (fun a => OracleComp.interpret ProbOracleComp.query (program req fin N count a)) := by
  have hqb : IsOraclePPTOn encBits encBool
      (fun w => OracleComp.interpret ProbOracleComp.query (queryBit w)) :=
    isOraclePPTOn_queryBit .id'
  have hstep : IsOraclePPTOn (encProd enc (encProd encUnary encUnary)) (encProd encUnary encUnary)
      (fun pair : α × ℕ × ℕ => OracleComp.interpret ProbOracleComp.query
        (searchStepProgram req pair.1 pair.2)) := by
    simp only [searchStepProgram, apply_ite (OracleComp.interpret ProbOracleComp.query),
      OracleComp.interpret_map, OracleComp.interpret_pure]
    realize_ppt
  have hit := IsOraclePPTOn.iterateWith_spec (input := enc)
    (stateEncoding := encProd encUnary encUnary) (count := count)
    (initial := fun a => ((0 : ℕ), N a))
    (step := fun a st => OracleComp.interpret ProbOracleComp.query (searchStepProgram req a st))
    hcount (by fun_prop) hstep (fun a _ st => st.1 ≤ st.2 ∧ st.2 ≤ N a)
    (fun a => ⟨Nat.zero_le _, le_rfl⟩) (fun a i st _ hinv next hnext => by
      unfold searchStepProgram at hnext
      by_cases h : st.1 < st.2
      · simp only [h, ↓reduceIte, OracleComp.interpret_map] at hnext
        obtain ⟨b, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      · simp only [h, ↓reduceIte, OracleComp.interpret_pure] at hnext
        exact OracleComp.eq_of_mem_supportWith_pure hnext ▸ hinv)
    (size := fun a => 3 * N a + 1) (by growth_poly) (fun a i st _ hinv => by enc_len)
  simp only [program, OracleComp.interpret_bind, OracleComp.interpret_iterate]
  realize_ppt

end KadinCensus


/-! ### Kadin's theorem -/

/-- **`UNSAT ∈ NP^S` is equivalent to `coNP ⊆ NP^S` across all encodings**, through
`Cslib.Complexity.CookLevin.UNSAT_coNPComplete`. Since `SATᶜ = UNSAT`
(`Cslib.Complexity.compl_SAT`), this also covers `SATᶜ ∈ NPWithOracle S encCNF`. -/
theorem UNSAT_mem_NPWithOracle_iff_forall_coNP_subset :
    UNSAT ∈ NPWithOracle S encCNF ↔
      ∀ {β : Type} (encB : β ↪ List Bool), coNP encB ⊆ NPWithOracle S encB :=
  ⟨fun h _ encB _ hL => (CookLevin.UNSAT_coNPComplete.2 encB _ hL).mem_NPWithOracle h,
    fun h => h encCNF CookLevin.UNSAT_coNPComplete.1⟩

/-- **`coNP ⊆ NP^S` over bit strings is equivalent to `UNSAT ∈ NP^S`**, via
`Cslib.Complexity.cnfDecoder` and `Cslib.Complexity.CookLevin.UNSAT_coNPComplete`. -/
theorem coNP_encBits_subset_NPWithOracle_iff_UNSAT :
    coNP encBits ⊆ NPWithOracle S encBits ↔ UNSAT ∈ NPWithOracle S encCNF := by
  refine ⟨fun h => ?_, fun h => UNSAT_mem_NPWithOracle_iff_forall_coNP_subset.1 h encBits⟩
  let U : Set (List Bool) := {w | cnfDecoder.decode w ∈ UNSAT}
  have hU : U ∈ coNP encBits :=
    PolyTimeReducible.mem_coNP
      ⟨cnfDecoder.decode, cnfDecoder.computableInPolyTime, fun _ => Iff.rfl⟩
      CookLevin.UNSAT_coNPComplete.1
  exact PolyTimeReducible.mem_NPWithOracle
    ⟨encCNF, (ComputableInPolyTime.id' (encIn := encCNF)).encoding_comp,
      fun φ => by simp [U, cnfDecoder.decode_enc]⟩ (h hU)

/-- **`NP^S ⊆ P^{NP[O(log n)]}` for every sparse `S ∈ NP`.** Binary search with requests to `SAT`
finds the census of `S` up to the length of the oracle words asked by an `NP^S` verifier, and one
more request at the exact census guesses the short members of `S` together with the `NP^S` witness
and simulates the verifier offline [Kadin, §5.4, pp. 56–57][Kadin1988Thesis]
([Kadin][Kadin1989]; [Hemaspaandra and Ogihara, Theorem 1.14][HemaspaandraOgihara2002]). -/
theorem NPWithOracle_subset_PNPLog_of_sparse (hsparse : S ∈ SPARSE encBits) (hS : S ∈ NP encBits)
    (enc : α ↪ List Bool) : NPWithOracle S enc ⊆ PNPLog enc := by
  classical
  intro L hL
  obtain ⟨p, V, hV, hLV⟩ := mem_NPWithOracle.1 hL
  let g : α × List Bool → Bool := fun x => !V x
  have hg : ComputableInPolyTimeWithOracle S g (encProd enc encBits) encBool :=
    hV.map (by fun_prop)
  obtain ⟨G, q, hG, hGg⟩ := hg.exists_listOracle_bool
  -- the oracle words asked on `(a, w)` with `|w| = p |enc a|` have length at most `m |enc a|`
  let m : Polynomial ℕ := q.comp (2 * Polynomial.X + 1 + p)
  have hD := KadinCensus.language_mem_NP (m := m) (p := p) hS hsparse hG
  obtain ⟨red, hred, hDred⟩ := CookLevin.SAT_npHard _ _ hD
  have hreqb (b : Bool) : ComputableInPolyTime (fun x : α × ℕ => encCNF (red (x.1, x.2, b)))
      (encProd enc encUnary) encBits := by
    realize_ppt
  have hmemA (x : α × ℕ × Bool) :
      encCNF (red x) ∈ encCNF '' SAT ↔ x ∈ KadinCensus.language S enc m p G := by
    rw [hDred x]
    exact ⟨fun ⟨_, h, he⟩ => encCNF.injective he ▸ h, fun h => ⟨_, h, rfl⟩⟩
  -- the census bound and the number of rounds
  obtain ⟨c, d, hcensus⟩ := exists_length_shortMembers_le hsparse
  let N : α → ℕ := fun a => c * (m.eval (enc a).length + 1) ^ d
  let count : α → ℕ := fun a => Nat.clog 2 (N a + 1)
  have hN : ComputableInPolyTime N enc encUnary :=
    ((ComputableInPolyTime.unary_eval (Polynomial.C c * (m + 1) ^ d)).comp
      (ComputableInPolyTime.encoding_length enc)).of_enc_eq fun a => by simp [N]
  have hcount : ComputableInPolyTime count enc encUnary :=
    (ComputableInPolyTime.unary_clog_const 2).comp
      (ComputableInPolyTime.unary_add' hN (ComputableInPolyTime.const 1))
  obtain ⟨K, hK⟩ := PolynomiallyBounded.exists_clog_le_mul_log
    (s := fun n => c * (m.eval n + 1) ^ d + 1) (by fun_prop)
  let prog := KadinCensus.program (fun x => encCNF (red (x.1, x.2, false)))
    (fun x => encCNF (red (x.1, x.2, true))) N count
  refine mem_PNPLog_of_mem_PWithOracleQueries (c := K + 1) image_SAT_mem_NP
    ⟨fun a => OracleComp.interpret (m := Id) (languageOracle (encCNF '' SAT)) (prog a),
      .of_program (KadinCensus.isOraclePPTOn_program (hreqb false) (hreqb true) hN hcount)
        fun a => ⟨rfl, ?_⟩, fun a => ?_⟩
  · refine (KadinCensus.length_queriesWith_program_le _ _ _ _ _ a).trans ?_
    dsimp only [N, count]
    nlinarith [hK (enc a).length, Nat.zero_le (Nat.log 2 (enc a).length)]
  -- correctness: binary search finds the census, and the last request decides `L`
  have hcen : KadinCensus.census S enc m a ≤ N a := hcensus _
  have hlt : N a < 2 ^ count a := Nat.lt_of_succ_le (Nat.le_pow_clog (by norm_num) _)
  have hlast := KadinCensus.mem_language_census_true_iff (S := S) (enc := enc) (m := m) (p := p)
    (G := G) (a := a) (g := g) fun w ℓ hw hℓ => hGg (a, w) ℓ fun s hs =>
      hℓ s (by simpa [m, length_encProd, hw] using hs)
  simp only [prog, KadinCensus.interpret_program, decide_eq_true_iff, hmemA,
    KadinCensus.mem_language_false_iff, KadinCensus.fst_iterate_searchStep hcen hlt, hlast, hLV a]
  exact exists_congr fun w => and_congr_right fun _ => by simp [g]

/-- **`coNP ⊆ NP^S` implies `Σ₂ ⊆ NP^S`**: a `Σ₂` problem projects a `Π₁ = coNP ⊆ NP^S` problem
along words `w` of polynomial length, which merges with the `NP^S` certificate into a single
witness block. Holds for every oracle `S`, without sparsity or `NP` assumptions. -/
theorem SigmaP_two_subset_NPWithOracle_of_coNP_subset {enc : α ↪ List Bool}
    (h : coNP (encProd enc encBits) ⊆ NPWithOracle S (encProd enc encBits)) :
    SigmaP 2 enc ⊆ NPWithOracle S enc := by
  intro L hL
  obtain ⟨p, B, hB, hLB⟩ := exists_mem_PiP_of_mem_SigmaP_succ (k := 1) hL
  rw [PiP_one_eq_coNP] at hB
  obtain ⟨pB, V, hV, hBV⟩ := mem_NPWithOracle.1 (h hB)
  let M : Polynomial ℕ := 2 * Polynomial.X + 1 + p
  let r : Polynomial ℕ := pB.comp M
  have hlen (a : α) (w : List Bool) (hw : w.length = p.eval (enc a).length) :
      (encProd enc encBits (a, w)).length = M.eval (enc a).length := by
    simp only [length_encProd, encBits_apply, hw, M, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
  refine mem_NPWithOracle.2 ⟨p + r,
    fun x => V ((x.1, x.2.take (p.eval (enc x.1).length)), x.2.drop (p.eval (enc x.1).length)),
    hV.preprocess (by polytime), fun a => ?_⟩
  rw [hLB a]
  constructor
  · rintro ⟨w, hw, hBw⟩
    obtain ⟨u, hu, hVu⟩ := (hBV (a, w)).1 hBw
    rw [hlen a w hw] at hu
    refine ⟨w ++ u, by simp [hw, hu, r], ?_⟩
    simpa [List.take_left' hw, List.drop_left' hw] using hVu
  · rintro ⟨z, hz, hVz⟩
    rw [Polynomial.eval_add] at hz
    refine ⟨z.take (p.eval (enc a).length), by simp [hz],
      (hBV _).2 ⟨z.drop (p.eval (enc a).length), ?_, hVz⟩⟩
    rw [hlen a _ (by simp [hz])]
    simp [hz, r]

/-- **Kadin's stronger theorem (`UNSAT = SATᶜ ∈ NP^S`)** [Kadin, §5.4, Theorem 5.12,
pp. 56–57][Kadin1988Thesis] (see also [Kadin][Kadin1989]): if `S ∈ NP` is sparse
and `UNSAT ∈ NPWithOracle S encCNF` (definitionally `SATᶜ ∈ NPWithOracle S encCNF`), then the
polynomial hierarchy collapses to `P^{NP[O(log n)]}`. -/
theorem PH_eq_PNPLog_of_sparse_of_UNSAT_mem_NPWithOracle (hsparse : S ∈ SPARSE encBits)
    (hS : S ∈ NP encBits) (hUNSAT : UNSAT ∈ NPWithOracle S encCNF) (enc : α ↪ List Bool) :
    PH enc = PNPLog enc := by
  have hSigma {β : Type} (encB : β ↪ List Bool) : SigmaP 2 encB ⊆ PNPLog encB :=
    (SigmaP_two_subset_NPWithOracle_of_coNP_subset
      (UNSAT_mem_NPWithOracle_iff_forall_coNP_subset.1 hUNSAT (encProd encB encBits))).trans
      (NPWithOracle_subset_PNPLog_of_sparse hsparse hS encB)
  have hPH : PH enc = SigmaP 2 enc :=
    PH_eq_SigmaP_of_PiP_subset_SigmaP (by decide) fun encB A hA =>
      (PNPLog_subset_SigmaP_two_inter_PiP_two encB
        (compl_compl A ▸ compl_mem_PNPLog (hSigma encB (compl_mem_SigmaP_iff.mpr hA)))).1
  rw [hPH]
  exact (hSigma enc).antisymm fun _ hA => (PNPLog_subset_SigmaP_two_inter_PiP_two enc hA).1

/-- **Kadin's stronger theorem (`coNP ⊆ NP^S`)** [Kadin, §5.4, Theorem 5.12,
pp. 56–57][Kadin1988Thesis] (see also [Kadin][Kadin1989]): if `S ∈ NP` is sparse and
`coNP encBits ⊆ NPWithOracle S encBits`, then `PH = P^{NP[O(log n)]}` for every instance
encoding. -/
theorem PH_eq_PNPLog_of_sparse_of_coNP_subset_NPWithOracle (hsparse : S ∈ SPARSE encBits)
    (hS : S ∈ NP encBits) (hcoNP : coNP encBits ⊆ NPWithOracle S encBits)
    (enc : α ↪ List Bool) : PH enc = PNPLog enc :=
  PH_eq_PNPLog_of_sparse_of_UNSAT_mem_NPWithOracle hsparse hS
    (coNP_encBits_subset_NPWithOracle_iff_UNSAT.1 hcoNP) enc

/-- **`Σ₂ ⊆ P^{NP[O(log n)]}` under a sparse Turing-complete set for `NP`.** Corollary of
`Cslib.Complexity.SigmaP_two_subset_NPWithOracle_of_coNP_subset` and
`Cslib.Complexity.NPWithOracle_subset_PNPLog_of_sparse`
[Hemaspaandra and Ogihara, Theorem 1.14][HemaspaandraOgihara2002]. -/
theorem SigmaP_two_subset_PNPLog_of_sparse (hsparse : S ∈ SPARSE encBits) (hS : S ∈ NP encBits)
    (hSAT : SAT ∈ PWithOracle S encCNF) (enc : α ↪ List Bool) :
    SigmaP 2 enc ⊆ PNPLog enc :=
  (SigmaP_two_subset_NPWithOracle_of_coNP_subset
    (UNSAT_mem_NPWithOracle_iff_forall_coNP_subset.1
      (PWithOracle_subset_NPWithOracle S encCNF (compl_mem_PWithOracle hSAT)) _)).trans
    (NPWithOracle_subset_PNPLog_of_sparse hsparse hS enc)

/-- **Kadin's theorem** [Kadin, §5.4, Theorem 5.12, pp. 56–57][Kadin1988Thesis]
([Kadin][Kadin1989]; [Hemaspaandra and Ogihara, Theorem 1.14][HemaspaandraOgihara2002]): if `NP`
has a sparse polynomial-time Turing-complete set, that is a
sparse `S ∈ NP` with `SAT` decided in polynomial time relative to `S`, then the polynomial
hierarchy is contained in `P^{NP[O(log n)]}`. -/
theorem PH_subset_PNPLog_of_sparse (hsparse : S ∈ SPARSE encBits) (hS : S ∈ NP encBits)
    (hSAT : SAT ∈ PWithOracle S encCNF) (enc : α ↪ List Bool) :
    PH enc ⊆ PNPLog enc :=
  (PH_eq_PNPLog_of_sparse_of_UNSAT_mem_NPWithOracle hsparse hS
    (PWithOracle_subset_NPWithOracle S encCNF (compl_mem_PWithOracle hSAT)) enc).subset

/-- **Kadin's theorem, `PH = Θ₂ᵖ`** [Kadin, §5.4, Theorem 5.12, pp. 56–57][Kadin1988Thesis]
([Kadin][Kadin1989]; [Hemaspaandra and Ogihara, Theorem 1.14][HemaspaandraOgihara2002]): if `NP`
has a sparse polynomial-time Turing-complete set, then the
polynomial hierarchy equals `P^{NP[O(log n)]}`. -/
theorem PH_eq_PNPLog_of_sparse (hsparse : S ∈ SPARSE encBits) (hS : S ∈ NP encBits)
    (hSAT : SAT ∈ PWithOracle S encCNF) (enc : α ↪ List Bool) :
    PH enc = PNPLog enc :=
  PH_eq_PNPLog_of_sparse_of_UNSAT_mem_NPWithOracle hsparse hS
    (PWithOracle_subset_NPWithOracle S encCNF (compl_mem_PWithOracle hSAT)) enc

end Cslib.Complexity
