/-
Copyright (c) 2026 Renfei Zhou, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.BellmanFord.Basic
public import CslibFrontier.Algorithms.WordRAM.CSR
public import CslibFrontier.Computability.WordRAM.ListOutput
public import CslibFrontier.Computability.WordRAM.Signed.Encoding
import CslibFrontier.Computability.GenericRAM.Signed.Fits
import CslibFrontier.Computability.WordRAM.Signed.Comparison
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Computability.WordRAM.SymbolicExec.StructFrame
import CslibFrontier.Foundations.Data.List.Fold

/-!
# The Bellman–Ford algorithm on the word RAM

Single-source shortest paths with possibly negative integer edge weights, and detection of
reachable negative cycles, implemented on the standard-basis word RAM
(`Cslib.WordRAM.Basis.standard`) in `O(|V|(|V| + |E|))` instructions
[Bellman][Bellman1958] [Cormen et al., Section 24.1][CLRS2009].

## Representation

An instance (`Cslib.Algorithms.WordRAM.BellmanFord.Instance`) is a directed multigraph on `Fin n`
with adjacency lists `adj : Fin n → List (Fin n × ℤ)` and source `source : Fin n`. Its input word
list (`Instance.encode`) mirrors `Cslib.Algorithms.Dijkstra.ListInstance.encode`: `n`, `source`,
the `n + 1` cumulative edge offsets `offset 0, …, offset n`, and the `m` edges in vertex order as
pairs `(target, Signed.encode weight)` using the width-independent sign-and-magnitude code
`Cslib.WordRAM.Signed.encode`.

Because `Signed.encode z` is never `1` (`encode_ne_one`), tentative distances in `WithTop ℤ` are
stored in one word each (`encodeDist`): `1` for `⊤` and `Signed.encode z` for a finite weight
`z : ℤ`. Signed addition and comparison are executed by `Cslib.WordRAM.Signed.add` and
`Cslib.WordRAM.Signed.less` using ordinary unsigned word instructions.

The program (`Cslib.Algorithms.WordRAM.BellmanFord.program`) writes the tentative distance array at
addresses `[outBase + 1, outBase + 1 + n)` just past the input, runs `n - 1` edge-relaxation
rounds followed by the negative-cycle check pass, writes the output header (`n` if no reachable
negative cycle exists, `0` otherwise) at `outBase`, and halts returning `outBase`. Under the list
output convention `Cslib.WordRAM.ExecutesList`, the output list (`answerWords G`) is `[]` when a
negative cycle is reachable from `source` and `[encodeDist (d 0), …, encodeDist (d (n - 1))]` for
the shortest-path distances `d` otherwise.

## Word-size condition

Across `n - 1` sequential rounds of `m` edge relaxations with edge magnitudes at most
`M = G.maxAbsWeight`, every finite intermediate distance has magnitude at most `(n - 1) m M`, and
every candidate sum `a + c` has magnitude at most `(n m + 1) M`. The envelope
`G.wordBound = 8 * (n + 1) * (m + 2) * (M + 2)` covers input length and words, memory addresses,
and the two extra sign/overflow bits required by `Cslib.WordRAM.Signed.exec_add`.

## Main definitions

* `Cslib.Algorithms.WordRAM.BellmanFord.Instance`: weighted digraph on `Fin n` with integer edge
  weights and source vertex.
* `Cslib.Algorithms.WordRAM.BellmanFord.Instance.encode`,
  `Cslib.Algorithms.WordRAM.BellmanFord.Instance.wordBound`: input word list and word-size envelope.
* `Cslib.Algorithms.WordRAM.BellmanFord.encodeDist`,
  `Cslib.Algorithms.WordRAM.BellmanFord.decodeDist`: single-word encoding of `WithTop ℤ`.
* `Cslib.Algorithms.WordRAM.BellmanFord.answerWords`,
  `Cslib.Algorithms.WordRAM.BellmanFord.decodeAnswer`: output word list and decoder back to
  `Option (Fin G.n → WithTop ℤ)`.
* `Cslib.Algorithms.WordRAM.BellmanFord.Reg.outBase`: output-list header register.
* `Cslib.Algorithms.WordRAM.BellmanFord.solver`,
  `Cslib.Algorithms.WordRAM.BellmanFord.program`: structured and flat word-RAM programs.

## Main results

* `Cslib.Algorithms.WordRAM.BellmanFord.decodeDist_encodeDist`,
  `Cslib.Algorithms.WordRAM.BellmanFord.decodeAnswer_answerWords`: lossless decoding of distances
  and outputs.
* `Cslib.Algorithms.WordRAM.BellmanFord.answerWords_eq_nil_iff`,
  `Cslib.Algorithms.WordRAM.BellmanFord.isShortestDist_of_answerWords_ne_nil`: negative-cycle
  characterization and shortest-path correctness of `answerWords`.
* `Cslib.Algorithms.WordRAM.BellmanFord.solver_spec`,
  `Cslib.Algorithms.WordRAM.BellmanFord.program_spec`,
  `Cslib.Algorithms.WordRAM.BellmanFord.computesListInTime_program`: execution within
  `64 * n * (n + m)` instructions at every word width `w` with `Fits w G.wordBound`.
* `Cslib.Algorithms.WordRAM.BellmanFord.not_readsWidth_program`,
  `Cslib.Algorithms.WordRAM.BellmanFord.isRandFree_program`: width-independence and determinism
  certificates for `program`.

## References

* [R. Bellman, *On a routing problem*][Bellman1958]
* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to
  Algorithms*][CLRS2009]
-/

@[expose] public section

namespace Cslib.Algorithms.WordRAM.BellmanFord

open Cslib.WordRAM Cslib.WordRAM.Signed
open Cslib.Algorithms.Lean.BellmanFord

/-! ### Single-word encoding of `WithTop ℤ` -/

/-- No integer has sign-and-magnitude code `1`: nonnegative integers have even codes and negative
integers have codes at least `3`. -/
theorem encode_ne_one (z : ℤ) : Signed.encode z ≠ 1 := by
  unfold Signed.encode
  split_ifs <;> omega

/-- Single-word encoding of `WithTop ℤ`: `1` for `⊤` and `Signed.encode z` for `(z : ℤ)`. -/
def encodeDist : WithTop ℤ → ℕ
  | ⊤ => 1
  | (z : ℤ) => Signed.encode z

/-- Decode a word produced by `encodeDist` back to `WithTop ℤ`. -/
def decodeDist (x : ℕ) : WithTop ℤ :=
  if x = 1 then ⊤ else (Signed.decode x : WithTop ℤ)

@[simp]
theorem encodeDist_top : encodeDist ⊤ = 1 := rfl

@[simp]
theorem encodeDist_coe (z : ℤ) : encodeDist (z : WithTop ℤ) = Signed.encode z := rfl

@[simp]
theorem encodeDist_eq_one_iff (d : WithTop ℤ) : encodeDist d = 1 ↔ d = ⊤ := by
  cases d <;> simp [encode_ne_one]

@[simp]
theorem decodeDist_encodeDist (d : WithTop ℤ) : decodeDist (encodeDist d) = d := by
  cases d <;> simp [decodeDist, encode_ne_one]

theorem encodeDist_injective : Function.Injective encodeDist :=
  Function.LeftInverse.injective decodeDist_encodeDist

/-! ### Problem instances and word encoding -/

/-- A single-source shortest-path instance on `Fin n` with signed integer edge weights. Parallel
edges and self-loops are permitted. -/
structure Instance where
  /-- Number of vertices. -/
  n : ℕ
  /-- Adjacency lists of `(target, weight)` pairs. -/
  adj : Fin n → List (Fin n × ℤ)
  /-- Source vertex. -/
  source : Fin n

namespace Instance

variable (G : Instance)

theorem n_pos : 0 < G.n := Fin.pos G.source

/-- Total number of directed edge entries across all adjacency lists. -/
def m : ℕ := CSR.m G.n G.adj

/-- Maximum absolute edge weight across all edges (`0` when `m = 0`). -/
def maxAbsWeight : ℕ :=
  Finset.univ.sup fun u => ((G.adj u).map (Int.natAbs ∘ Prod.snd)).foldr max 0

theorem natAbs_le_maxAbsWeight {u : Fin G.n} {e : Fin G.n × ℤ} (he : e ∈ G.adj u) :
    e.2.natAbs ≤ G.maxAbsWeight :=
  (List.le_max_of_le (List.mem_map.2 ⟨e, he, rfl⟩) le_rfl).trans
    (Finset.le_sup (f := fun u => ((G.adj u).map (Int.natAbs ∘ Prod.snd)).foldr max 0)
      (Finset.mem_univ u))

/-- Cumulative number of edges leaving vertices `< u`. -/
def offset (u : ℕ) : ℕ :=
  CSR.offset G.n G.adj u

/-- Word-list encoding of `G`: `n`, `source`, the `n + 1` offsets `offset 0, …, offset n`, and
then all edges in vertex order as two words `(target, Signed.encode weight)`. -/
def encode : List ℕ :=
  CSR.encode G.n G.source G.adj Signed.encode

/-- First memory address past the input in `State.init G.encode`, used as the output-list header. -/
def outAddrBase : ℕ := G.n + 2 * G.m + 4

/-- Base address of the `n`-word tentative distance table (`outAddrBase + 1`). -/
private abbrev distAddrBase : ℕ := G.outAddrBase + 1

/-- Word-size envelope covering input length and words, memory addresses, and intermediate signed
path weights of magnitude at most `(n * m + 1) * maxAbsWeight`. -/
def wordBound : ℕ := 8 * (G.n + 1) * (G.m + 2) * (G.maxAbsWeight + 2)

private theorem offset_add_lt_m (u : Fin G.n) {i : ℕ} (hi : i < (G.adj u).length) :
    G.offset u + i < G.m :=
  CSR.offset_add_lt_m G.n G.adj u hi

/-- The encoded input has `n + 2 * m + 3` words. -/
theorem encode_length : G.encode.length = G.n + 2 * G.m + 3 :=
  CSR.encode_length G.n G.source G.adj Signed.encode

theorem offset_succ {u : ℕ} (hu : u < G.n) :
    G.offset (u + 1) = G.offset u + (G.adj ⟨u, hu⟩).length :=
  CSR.offset_succ G.n G.adj hu

theorem offset_n : G.offset G.n = G.m :=
  CSR.offset_n G.n G.adj

theorem offset_mono {u v : ℕ} (h : u ≤ v) : G.offset u ≤ G.offset v :=
  CSR.offset_mono G.n G.adj h

theorem init_len {r : ℕ} : (Data.init G.encode : Data r).mem 0 = G.n + 2 * G.m + 3 :=
  CSR.init_len G.n G.source G.adj Signed.encode

theorem init_n {r : ℕ} : (Data.init G.encode : Data r).mem 1 = G.n :=
  CSR.init_n G.n G.source G.adj Signed.encode

theorem init_source {r : ℕ} : (Data.init G.encode : Data r).mem 2 = G.source :=
  CSR.init_source G.n G.source G.adj Signed.encode

theorem init_offset {r : ℕ} {u : ℕ} (hu : u ≤ G.n) :
    (Data.init G.encode : Data r).mem (3 + u) = G.offset u :=
  Nat.add_comm 3 u ▸ CSR.init_offset G.n G.source G.adj Signed.encode hu

private theorem le_wordBound_linear {x : ℕ} (hx : x ≤ 2 * G.n + 2 * G.m + 32) :
    x ≤ G.wordBound := by
  have : 8 * (G.n + 1) * (G.m + 2) * 2 ≤ G.wordBound := Nat.mul_le_mul_left _ (by omega)
  grind

private theorem fits_of_linear {w x : ℕ} (hfit : Fits w G.wordBound)
    (hx : x ≤ 2 * G.n + 2 * G.m + 32) : Fits w x :=
  hfit.of_le (G.le_wordBound_linear hx)

theorem init_target {r : ℕ} (u : Fin G.n) {i : ℕ} (hi : i < (G.adj u).length) :
    (Data.init G.encode : Data r).mem ((G.n + 4) + 2 * (G.offset u + i)) =
      ((G.adj u)[i].1 : ℕ) :=
  (by omega : (G.n + 4) + 2 * (G.offset u + i) = 2 * (G.offset u + i) + G.n + 4) ▸
    CSR.init_target G.n G.source G.adj Signed.encode u hi

theorem init_weight {r : ℕ} (u : Fin G.n) {i : ℕ} (hi : i < (G.adj u).length) :
    (Data.init G.encode : Data r).mem ((G.n + 4) + 2 * (G.offset u + i) + 1) =
      Signed.encode (G.adj u)[i].2 :=
  (by omega : (G.n + 4) + 2 * (G.offset u + i) + 1 = 2 * (G.offset u + i) + G.n + 5) ▸
    CSR.init_weight G.n G.source G.adj Signed.encode u hi

/-- Whenever `G.wordBound` fits in `w` bits, the encoded input words fit in `w` bits. -/
theorem inputFits_encode {w : ℕ} (hfit : Fits w G.wordBound) : InputFits w G.encode := by
  refine CSR.inputFits_encode G.n G.source G.adj Signed.encode
    (show G.n + 2 * G.m + 3 ≤ _ from G.le_wordBound_linear (by omega)) (fun u e he => ?_) hfit
  have := Signed.encode_le_two_mul_add_one (G.natAbs_le_maxAbsWeight he)
  have : 8 * (G.maxAbsWeight + 2) ≤ G.wordBound :=
    Nat.mul_le_mul_right _ (by grind : 8 ≤ 8 * (G.n + 1) * (G.m + 2))
  omega

end Instance

/-! ### Output specification -/

/-- Output word list of Bellman–Ford on `G`: `[]` when a negative cycle is reachable from
`G.source`, and `[encodeDist (d 0), …, encodeDist (d (n - 1))]` otherwise. -/
def answerWords (G : Instance) : List ℕ :=
  match bellmanFord G.adj (List.finRange G.n) G.source with
  | none => []
  | some d => (List.finRange G.n).map fun v => encodeDist (d v)

/-- Decode the output word list of `program` back to `Option (Fin G.n → WithTop ℤ)`. -/
def decodeAnswer (G : Instance) (ws : List ℕ) : Option (Fin G.n → WithTop ℤ) :=
  if ws.isEmpty then none
  else some fun v => decodeDist (ws.getD v.val 1)

theorem length_answerWords_le (G : Instance) : (answerWords G).length ≤ G.n := by
  unfold answerWords
  split <;> simp

/-- Decoding `answerWords G` recovers `bellmanFord G.adj (List.finRange G.n) G.source` exactly. -/
@[simp]
theorem decodeAnswer_answerWords (G : Instance) :
    decodeAnswer G (answerWords G) = bellmanFord G.adj (List.finRange G.n) G.source := by
  unfold decodeAnswer answerWords
  cases bellmanFord G.adj (List.finRange G.n) G.source <;>
    simp [List.isEmpty_iff, G.n_pos.ne', List.getD_eq_getElem?_getD]

/-- `answerWords G` is empty if and only if a negative cycle is reachable from `G.source`. -/
theorem answerWords_eq_nil_iff (G : Instance) :
    answerWords G = [] ↔ NegCycleReachable G.adj G.source := by
  rw [← bellmanFord_eq_none_iff (vs := List.finRange G.n) List.mem_finRange]
  unfold answerWords
  cases bellmanFord G.adj (List.finRange G.n) G.source <;> simp [G.n_pos.ne']

/-- When `answerWords G ≠ []`, entry `v` decodes to the shortest-path weight from `G.source` to
`v`. -/
theorem isShortestDist_of_answerWords_ne_nil {G : Instance} (h : answerWords G ≠ [])
    (v : Fin G.n) :
    IsShortestDist G.adj G.source v (decodeDist ((answerWords G).getD v.val 1)) := by
  unfold answerWords at h ⊢
  cases hbf : bellmanFord G.adj (List.finRange G.n) G.source with
  | none => simp [hbf] at h
  | some d =>
    simpa [List.getD_eq_getElem?_getD] using
      isShortestDist_of_bellmanFord_eq_some List.mem_finRange hbf v

end Cslib.Algorithms.WordRAM.BellmanFord

end

public section

namespace Cslib.Algorithms.WordRAM.BellmanFord

open Cslib.WordRAM Cslib.WordRAM.Signed
open Cslib.Algorithms.Lean.BellmanFord

/-! ### Magnitude envelope of intermediate Bellman–Ford estimates -/

/-- Every finite estimate in `d` has absolute value at most `B`. -/
private def MagBounded {V : Type*} (B : ℕ) (d : V → WithTop ℤ) : Prop :=
  ∀ v (z : ℤ), d v = z → z.natAbs ≤ B

private theorem MagBounded.mono {V : Type*} {B₁ B₂ : ℕ} {d : V → WithTop ℤ}
    (hd : MagBounded B₁ d) (hle : B₁ ≤ B₂) : MagBounded B₂ d :=
  fun v z hv => (hd v z hv).trans hle

private theorem magBounded_init {V : Type*} [DecidableEq V] (s : V) :
    MagBounded 0 (init (W := ℤ) s) := fun v z hv => by
  by_cases hvs : v = s <;> simp_all [init]

private theorem magBounded_relax {V : Type*} [DecidableEq V] {B M : ℕ} {d : V → WithTop ℤ}
    (hd : MagBounded B d) (u v : V) {c : ℤ} (hc : c.natAbs ≤ M) :
    MagBounded (B + M) (relax d u v c) := fun x z hx => by
  unfold relax at hx
  by_cases h : d u + c < d v ∧ x = v
  · cases hdu : d u with
    | top => simp [hdu] at h
    | coe a =>
      have := hd u a hdu
      have := Int.natAbs_add_le a c
      simp only [h.1, ↓reduceIte, h.2, Function.update_self] at hx
      rw [hdu, ← WithTop.coe_add, WithTop.coe_eq_coe] at hx
      omega
  · exact (hd x z (by by_cases hlt : d u + c < d v <;> simp_all [Function.update])).trans
      (Nat.le_add_right _ _)

private theorem magBounded_scan {V : Type*} [DecidableEq V] {M : ℕ} (u : V) :
    ∀ (es : List (V × ℤ)) {B : ℕ} {d : V → WithTop ℤ},
      (∀ e ∈ es, e.2.natAbs ≤ M) → MagBounded B d →
      MagBounded (B + es.length * M) (es.foldl (fun d e => relax d u e.1 e.2) d)
  | [], _, _, _, hd => by simpa using hd
  | e :: es, _, _, hes, hd => by
    rw [List.foldl_cons, List.length_cons, Nat.succ_mul, ← Nat.add_assoc, Nat.add_right_comm]
    exact magBounded_scan u es (fun _ he' => hes _ (List.mem_cons_of_mem _ he'))
      (magBounded_relax hd u e.1 (hes e List.mem_cons_self))

private theorem magBounded_iterate_round (G : Instance) :
    ∀ (k : ℕ) {B : ℕ} {d : Fin G.n → WithTop ℤ},
      MagBounded B d →
      MagBounded (B + k * (G.m * G.maxAbsWeight))
        ((Lean.BellmanFord.round G.adj (List.finRange G.n))^[k] d)
  | 0, _, _, hd => by simpa using hd
  | k + 1, B, d, hd => by
    have hlist (us : List (Fin G.n)) : ∀ {B₀ : ℕ} {d₀ : Fin G.n → WithTop ℤ}, MagBounded B₀ d₀ →
        MagBounded (B₀ + (us.map fun u => (G.adj u).length).sum * G.maxAbsWeight)
          (us.foldl (fun d u => (G.adj u).foldl (fun d e => relax d u e.1 e.2) d) d₀) := by
      induction us with
      | nil => exact fun h => by simpa using h
      | cons u us ih =>
        intro _ _ h
        simp only [List.foldl_cons, List.map_cons, List.sum_cons, Nat.add_mul, ← Nat.add_assoc]
        exact ih (magBounded_scan u (G.adj u) (fun _ he => G.natAbs_le_maxAbsWeight he) h)
    have hsum : ((List.finRange G.n).map fun u => (G.adj u).length).sum = G.m := by
      simpa [Instance.offset, CSR.offset,
        List.take_of_length_le (show (List.finRange G.n).length ≤ G.n by simp)] using G.offset_n
    rw [Function.iterate_succ_apply, Nat.succ_mul, Nat.add_comm (k * _), ← Nat.add_assoc]
    exact magBounded_iterate_round G k (hsum ▸ hlist (List.finRange G.n) hd)

private theorem signed_fits_of_wordBound {G : Instance} {w : ℕ} (hfit : Fits w G.wordBound) :
    GenericRAM.Signed.Fits (w - 2) (((G.n * G.m + 1) * G.maxAbsWeight : ℕ) : ℤ) := by
  have hlt8 : 8 * ((G.n * G.m + 1) * G.maxAbsWeight + 1) < 2 ^ w := hfit.of_le <| by
    have := Nat.mul_le_mul_right G.maxAbsWeight (by grind : G.n * G.m + 1 ≤ (G.n + 1) * (G.m + 2))
    have : 1 ≤ (G.n + 1) * (G.m + 2) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    grind [Instance.wordBound]
  have hw4 : 3 < w := by
    by_contra h
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : w ≤ 3)
    omega
  have hpow : 2 ^ w = 8 * 2 ^ (w - 2 - 1) := by
    conv_lhs => rw [show w = 3 + (w - 2 - 1) by omega, Nat.pow_add]
  have h0 : (0 : ℤ) ≤ 2 ^ (w - 2 - 1) := pow_nonneg (by decide) _
  exact ⟨by omega, by omega,
    by exact_mod_cast (by omega : (G.n * G.m + 1) * G.maxAbsWeight < 2 ^ (w - 2 - 1))⟩

/-! ### Registers and structured Word-RAM program -/

namespace Reg

/-- Constant `0` (`= encodeDist (0 : WithTop ℤ)`). -/
private abbrev cZero : Fin (21 + 9) := ⟨9, by decide⟩
/-- Constant `1` (`= encodeDist ⊤`). -/
private abbrev cOne : Fin (21 + 9) := ⟨10, by decide⟩
/-- Constant `2`. -/
private abbrev cTwo : Fin (21 + 9) := ⟨11, by decide⟩
/-- Constant `3` (base of the offset array). -/
private abbrev cThree : Fin (21 + 9) := ⟨12, by decide⟩
/-- Vertex count `n`. -/
private abbrev nv : Fin (21 + 9) := ⟨13, by decide⟩
/-- Source vertex `source`. -/
private abbrev src : Fin (21 + 9) := ⟨14, by decide⟩
/-- Base address `n + 4` of the edge array. -/
private abbrev ebase : Fin (21 + 9) := ⟨15, by decide⟩
/-- Output-list header address `outAddrBase`. -/
abbrev outBase : Fin (21 + 9) := ⟨16, by decide⟩
/-- Distance-table base address `distAddrBase = outAddrBase + 1`. -/
private abbrev dbase : Fin (21 + 9) := ⟨17, by decide⟩
/-- Round index `0 .. n - 1`. -/
private abbrev rnd : Fin (21 + 9) := ⟨18, by decide⟩
/-- Round limit `n - 1`. -/
private abbrev rndLim : Fin (21 + 9) := ⟨19, by decide⟩
/-- Current vertex `u`. -/
private abbrev u : Fin (21 + 9) := ⟨20, by decide⟩
/-- Current edge cursor `j`. -/
private abbrev j : Fin (21 + 9) := ⟨21, by decide⟩
/-- End of `u`'s edges `offset (u + 1)`. -/
private abbrev jEnd : Fin (21 + 9) := ⟨22, by decide⟩
/-- Encoded tentative distance `encodeDist (d u)`. -/
private abbrev du : Fin (21 + 9) := ⟨23, by decide⟩
/-- Current edge target `v`. -/
private abbrev vReg : Fin (21 + 9) := ⟨24, by decide⟩
/-- Encoded edge weight `Signed.encode c`. -/
private abbrev wc : Fin (21 + 9) := ⟨25, by decide⟩
/-- Encoded tentative distance `encodeDist (d v)`. -/
private abbrev dv : Fin (21 + 9) := ⟨26, by decide⟩
/-- Encoded candidate weight `Signed.encode (a + c)`. -/
private abbrev sumReg : Fin (21 + 9) := ⟨27, by decide⟩
/-- Scratch memory address. -/
private abbrev addr : Fin (21 + 9) := ⟨28, by decide⟩
/-- Check-pass accumulator (`1` if all edges so far satisfy `d v ≤ d u + c`, `0` otherwise). -/
private abbrev ok : Fin (21 + 9) := ⟨29, by decide⟩

end Reg

open Reg

/-- Initialize constants, dimensions, and base addresses from `State.init G.encode`. -/
private def setupCode : Code .standard (21 + 9) := ram[
  cZero ← #0; cOne ← #1; cTwo ← #2; cThree ← #3;
  outBase ← *cZero; outBase ← outBase + cOne; dbase ← outBase + cOne;
  nv ← *cOne; src ← *cTwo;
  ebase ← nv + cThree; ebase ← ebase + cOne ]

/-- Body setting `mem[dbase + u] := 1` (`⊤`). -/
private def initBody : Code .standard (21 + 9) := ram[
  addr ← dbase + u; *addr ← cOne; u ← u + cOne ]

/-- Initialize `d` to `0` at `src` and `⊤` elsewhere. -/
private def initCode : Code .standard (21 + 9) := ram[
  u ← cZero;
  ⟪.loop (.lt u nv) initBody⟫;
  addr ← dbase + src; *addr ← cZero ]

/-- Test whether edge `j` out of `u` strictly improves `d v`, setting `Signed.result` to
`(decide (d u + c < d v)).toNat`, `vReg` to `v`, and (when improving) `sumReg` to
`encodeDist (d u + c)` without modifying memory. -/
private def testImproveCode : Code .standard (21 + 9) := ram[
  addr ← dbase + u; du ← *addr;
  addr ← cTwo * j; addr ← ebase + addr; vReg ← *addr;
  addr ← addr + cOne; wc ← *addr;
  if du = cOne then [ result ← cZero ]
  else [
    left ← du; right ← wc; ⟪Signed.add⟫; sumReg ← result;
    addr ← dbase + vReg; dv ← *addr;
    if dv = cOne then [ result ← cOne ]
    else [
      left ← sumReg; right ← dv; ⟪Signed.less⟫ ] ] ]

/-- Relax edge `j` out of `u`. -/
private def relaxEdgeCode : Code .standard (21 + 9) :=
  testImproveCode.seq (ram[
    if result = cOne then [ addr ← dbase + vReg; *addr ← sumReg ] else [ dv ← dv ] ])

/-- Loop over edges `j ∈ [offset u, offset (u + 1))` relaxing out-edges of `u`. -/
private def relaxEdgeLoop : Code .standard (21 + 9) :=
  .loop (.lt j jEnd) (ram[ ⟪relaxEdgeCode⟫; j ← j + cOne ])

/-- Load `[offset u, offset (u + 1))` into `[j, jEnd)`. -/
private def scanVertexPrep : Code .standard (21 + 9) := ram[
  addr ← cThree + u; j ← *addr; addr ← addr + cOne; jEnd ← *addr ]

/-- Scan all out-edges of vertex `u` in a relaxation round. -/
private def scanVertexCode : Code .standard (21 + 9) :=
  scanVertexPrep.seq relaxEdgeLoop

/-- One full Bellman–Ford relaxation round over `u = 0, …, n - 1`. -/
private def roundCode : Code .standard (21 + 9) :=
  (ram[ u ← cZero ]).seq (.loop (.lt u nv) (scanVertexCode.seq (ram[ u ← u + cOne ])))

/-- Execute `n - 1` relaxation rounds. -/
private def roundsCode : Code .standard (21 + 9) :=
  (ram[ rndLim ← nv - cOne; rnd ← cZero ]).seq
    (.loop (.lt rnd rndLim) (roundCode.seq (ram[ rnd ← rnd + cOne ])))

/-- Check whether edge `j` out of `u` can still be relaxed, clearing `ok` if `d u + c < d v`. -/
private def checkEdgeCode : Code .standard (21 + 9) :=
  testImproveCode.seq (ram[ if result = cOne then [ ok ← cZero ] else [ dv ← dv ] ])

/-- Loop checking edges `j ∈ [offset u, offset (u + 1))` out of `u`. -/
private def checkEdgeLoop : Code .standard (21 + 9) :=
  .loop (.lt j jEnd) (ram[ ⟪checkEdgeCode⟫; j ← j + cOne ])

/-- Scan all out-edges of `u` during the negative-cycle check. -/
private def checkVertexCode : Code .standard (21 + 9) :=
  scanVertexPrep.seq checkEdgeLoop

/-- Negative-cycle check pass over all vertices and edges. -/
private def checkCode : Code .standard (21 + 9) :=
  (ram[ ok ← cOne; u ← cZero ]).seq
    (.loop (.lt u nv) (checkVertexCode.seq (ram[ u ← u + cOne ])))

/-- Write output length header (`nv` on `ok = 1`, `0` on `ok = 0`) at `outBase`. -/
private def finishCode : Code .standard (21 + 9) := ram[
  if ok = cOne then [ *outBase ← nv ] else [ *outBase ← cZero ] ]

/-- Complete structured Bellman–Ford solver leaving output header address in `outBase`. -/
def solver : Code .standard (21 + 9) := ram[
  ⟪setupCode⟫; ⟪initCode⟫; ⟪roundsCode⟫; ⟪checkCode⟫; ⟪finishCode⟫ ]

/-- Flat Word-RAM Bellman–Ford program returning `answerWords G` via `ExecutesList`. -/
def program : Program .standard (21 + 9) := solver.program outBase

/-! ### Machine state invariants and step specifications -/

/-- Fixed registers and untouched input memory `[0, G.outAddrBase)` maintained throughout execution
after `setupCode`. -/
private structure CtxInv (G : Instance) (x : Data (21 + 9)) : Prop where
  czero : x.regs cZero = 0
  cone : x.regs cOne = 1
  ctwo : x.regs cTwo = 2
  cthree : x.regs cThree = 3
  hnv : x.regs nv = G.n
  hsrc : x.regs src = G.source
  hebase : x.regs ebase = G.n + 4
  houtBase : x.regs outBase = G.outAddrBase
  hdbase : x.regs dbase = G.distAddrBase
  mem_input : ∀ a < G.outAddrBase, x.mem a = (Data.init G.encode : Data (21 + 9)).mem a

/-- Memory cells `[G.distAddrBase, G.distAddrBase + G.n)` represent `d : Fin G.n → WithTop ℤ`. -/
private def DistRep (G : Instance) (d : Fin G.n → WithTop ℤ) (mem : ℕ → ℕ) : Prop :=
  ∀ v : Fin G.n, mem (G.distAddrBase + v.val) = encodeDist (d v)

attribute [local wram_arith] Instance.outAddrBase Instance.distAddrBase

private theorem CtxInv.offset_eq {G : Instance} {x : Data (21 + 9)} (hx : CtxInv G x)
    {u₀ : ℕ} (hu₀ : u₀ ≤ G.n) : x.mem (3 + u₀) = G.offset u₀ :=
  (hx.mem_input (3 + u₀) (by wram_omega)).trans (G.init_offset hu₀)

private theorem distRep_update {G : Instance} {d : Fin G.n → WithTop ℤ} {mem : ℕ → ℕ}
    (hd : DistRep G d mem) (v : Fin G.n) (val : WithTop ℤ) :
    DistRep G (Function.update d v val)
      (Function.update mem (G.distAddrBase + v.val) (encodeDist val)) := fun x => by
  by_cases hxv : x = v <;> simp_all [Function.update, Fin.ext_iff, hd x]

/-- `setupCode` establishes `CtxInv G` in `11` instructions without modifying memory. -/
private theorem setupCode_spec (G : Instance) {w : ℕ} (hfit : Fits w G.wordBound) :
    ∃ y, ExecWithin w setupCode (Data.init G.encode) y 11 ∧ CtxInv G y := by
  have hlin : Fits w (2 * G.n + 2 * G.m + 32) := G.fits_of_linear hfit le_rfl
  wram_exec [setupCode, Data.init_regs, G.init_len, G.init_n, G.init_source]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ => rfl⟩ <;>
    wram_simp [Instance.distAddrBase, Instance.outAddrBase, Nat.add_assoc]

/-- `initCode` initializes `DistRep G (init G.source)` in at most `5 * G.n + 5` instructions. -/
private theorem initCode_spec (G : Instance) {w : ℕ} (hfit : Fits w G.wordBound)
    {x : Data (21 + 9)} (hx : CtxInv G x) :
    ∃ y, ExecWithin w initCode x y (5 * G.n + 5) ∧ CtxInv G y ∧
      DistRep G (init G.source) y.mem := by
  have hlin : Fits w (2 * G.n + 2 * G.m + 32) := G.fits_of_linear hfit le_rfl
  wram_exec * [initCode]
  wram_loop_count (fun k y => CtxInv G y ∧ ∀ i < k, y.mem (G.distAddrBase + i) = 1)
    limit G.n cost 3
  · struct_frame hx
  · intro k hk v m hu_k ⟨hyc, hym⟩
    wram_exec * [initBody, hu_k]
    refine ⟨by wram_simp [hu_k], by struct_frame hyc, fun i hi => ?_⟩
    wram_simp [Data.write_mem, Function.update_apply]
    split_ifs <;> [rfl; exact hym i (by omega)]
  · intro v m _ ⟨hyc, hym⟩
    have := G.source.isLt
    wram_exec *
    refine ⟨by struct_frame hyc, fun v₀ => ?_⟩
    wram_simp [Data.write_mem, init, Function.update_apply, Nat.add_left_cancel_iff, Fin.val_inj]
    split_ifs <;> [rfl; exact hym v₀.val v₀.isLt]

/-- `testImproveCode` decides `d u₀ + c₀ < d v₀` in at most `44` instructions without modifying
memory. -/
private theorem testImproveCode_spec (G : Instance) {w : ℕ} (hfit : Fits w G.wordBound)
    (u₀ : Fin G.n) {i : ℕ} (hi : i < (G.adj u₀).length) {d : Fin G.n → WithTop ℤ}
    (hd_mag : MagBounded (G.n * G.m * G.maxAbsWeight) d) {x : Data (21 + 9)} (hx : CtxInv G x)
    (hd : DistRep G d x.mem) (hu : x.regs u = u₀.val) (hj : x.regs j = G.offset u₀ + i) :
    ∃ y, ExecWithin w testImproveCode x y 44 ∧ y.mem = x.mem ∧
      y.regs Signed.result =
        (decide (d u₀ + (G.adj u₀)[i].2 < d (G.adj u₀)[i].1)).toNat ∧
      y.regs vReg = (G.adj u₀)[i].1.val ∧
      (d u₀ + (G.adj u₀)[i].2 < d (G.adj u₀)[i].1 →
        y.regs sumReg = encodeDist (d u₀ + (G.adj u₀)[i].2)) := by
  have hSfit := signed_fits_of_wordBound hfit
  have hw1 := hSfit.1
  have hlin : Fits w (2 * G.n + 2 * G.m + 32) := G.fits_of_linear hfit le_rfl
  set v₀ := (G.adj u₀)[i].1
  set c₀ := (G.adj u₀)[i].2
  have hj_lt := G.offset_add_lt_m u₀ hi
  have htm : x.mem ((G.n + 4) + 2 * (G.offset u₀ + i)) = v₀.val :=
    (hx.mem_input _ (by wram_omega)).trans (G.init_target u₀ hi)
  have hwm : x.mem ((G.n + 4) + 2 * (G.offset u₀ + i) + 1) = Signed.encode c₀ :=
    (hx.mem_input _ (by wram_omega)).trans (G.init_weight u₀ hi)
  cases hdu : d u₀ with
  | top =>
    have hnot : ¬ (⊤ : WithTop ℤ) + (c₀ : WithTop ℤ) < d v₀ :=
      WithTop.top_add (c₀ : WithTop ℤ) ▸ not_top_lt
    wram_exec * [testImproveCode, hd u₀, hdu, encodeDist_top, htm, hwm]
    exact ⟨rfl, by wram_simp [decide_eq_false hnot, Bool.toNat_false], by wram_simp,
      fun h => absurd h hnot⟩
  | coe a =>
    have ha_sfit : GenericRAM.Signed.Fits (w - 2) a :=
      hSfit.of_natAbs_le ((hd_mag u₀ a hdu).trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))
    have hc_sfit : GenericRAM.Signed.Fits (w - 2) c₀ :=
      hSfit.of_natAbs_le ((G.natAbs_le_maxAbsWeight (List.getElem_mem hi)).trans
        (Nat.le_mul_of_pos_left _ (by omega)))
    wram_exec * [testImproveCode, hd u₀, hdu, encodeDist_coe, htm, hwm, encode_ne_one a]
    wram_call (by simpa only [show (w - 2) + 2 = w by omega] using
      Signed.exec_add ha_sfit hc_sfit _ (by wram_simp) (by wram_simp)) framed [Signed.Frame]
      with v₁ m₁ ⟨hy₁_res, rfl, -⟩
    dsimp only [GenericRAM.Signed.Arithmetic.eval] at hy₁_res
    cases hdv : d v₀ with
    | top =>
      wram_exec * [hy₁_res, hd v₀, hdv, encodeDist_top]
      exact ⟨by wram_simp,
        by wram_simp [← WithTop.coe_add]; simp [WithTop.coe_lt_top],
        by wram_simp *, fun _ => by wram_simp [← WithTop.coe_add, encodeDist_coe]⟩
    | coe b =>
      wram_exec * [hy₁_res, hd v₀, hdv, encodeDist_coe, encode_ne_one b]
      wram_call (Signed.exec_less (a := a + c₀) (b := b) (by fits) _ (by wram_simp) (by wram_simp))
        framed [Signed.Frame] with v₂ m₂ ⟨hy₂_res, rfl, -⟩
      refine ⟨rfl, ?_, fun _ => by rw [← WithTop.coe_add, encodeDist_coe]⟩
      by_cases hlt : a + c₀ < b <;> simp [hy₂_res, hlt, ← WithTop.coe_add]

/-- `relaxEdgeCode` executes a single `relax` step in at most `47` instructions. -/
private theorem relaxEdgeCode_spec (G : Instance) {w : ℕ} (hfit : Fits w G.wordBound)
    (u₀ : Fin G.n) {i : ℕ} (hi : i < (G.adj u₀).length) {d : Fin G.n → WithTop ℤ}
    (hd_mag : MagBounded (G.n * G.m * G.maxAbsWeight) d) {x : Data (21 + 9)} (hx : CtxInv G x)
    (hd : DistRep G d x.mem) (hu : x.regs u = u₀.val) (hj : x.regs j = G.offset u₀ + i) :
    ∃ y, ExecWithin w relaxEdgeCode x y 47 ∧ CtxInv G y ∧
      DistRep G (relax d u₀ (G.adj u₀)[i].1 (G.adj u₀)[i].2) y.mem := by
  refine WP.exists_execWithin ?_
  unfold relaxEdgeCode
  wram_call (testImproveCode_spec G hfit u₀ hi hd_mag hx hd hu hj) framed
    with v m ⟨rfl, hres, hv, hsum⟩
  by_cases himp : d u₀ + (G.adj u₀)[i].2 < d (G.adj u₀)[i].1
  · have hlin : Fits w (2 * G.n + 2 * G.m + 32) := G.fits_of_linear hfit le_rfl
    wram_exec * [show v Signed.result = 1 by simpa [himp] using hres, hv, hsum himp]
    exact ⟨by struct_frame hx,
      by simpa only [relax, himp, ↓reduceIte, Data.write_mem, Data.set_mem, Data.havoc_mem] using
        distRep_update hd _ _⟩
  · wram_exec * [show v Signed.result = 0 by simpa [himp] using hres]
    exact ⟨by struct_frame,
      by simpa only [relax, himp, ↓reduceIte, Data.set_mem, Data.havoc_mem] using hd⟩

/-- Shared two-level pass over all vertices `u = 0, …, G.n - 1` and out-edges
`j ∈ [offset u, offset (u + 1))` executing `edgeCode`. -/
private theorem allEdgesLoop_spec (G : Instance) {w : ℕ} (hfit : Fits w G.wordBound)
    (edgeCode : Code .standard (21 + 9))
    (hpres_j : edgeCode.Preserves j) (hpres_jEnd : edgeCode.Preserves jEnd)
    (hpres_u : edgeCode.Preserves u) {α : Type*}
    (Inv : ℕ → α → (ℕ → ℕ) → ℕ → Prop) (step : α → Fin G.n → Fin G.n × ℤ → α)
    (hstep : ∀ (u₀ : Fin G.n) (i : ℕ) (hi : i < (G.adj u₀).length) (a : α) (z : Data (21 + 9)),
      CtxInv G z → z.regs u = u₀.val → z.regs j = G.offset u₀ + i →
      Inv (G.offset u₀ + i) a z.mem (z.regs ok) →
      ∃ y, ExecWithin w edgeCode z y 47 ∧ CtxInv G y ∧
        Inv (G.offset u₀ + i + 1) (step a u₀ (G.adj u₀)[i]) y.mem (y.regs ok))
    (a₀ : α) {x₀ : Data (21 + 9)} (hx₀ : CtxInv G x₀) (hu₀ : x₀.regs u = 0)
    (hInv₀ : Inv 0 a₀ x₀.mem (x₀.regs ok)) :
    ∃ y, ExecWithin w
        (.loop (.lt u nv)
          ((scanVertexPrep.seq (.loop (.lt j jEnd) (ram[ ⟪edgeCode⟫; j ← j + cOne ]))).seq
            (ram[ u ← u + cOne ])))
        x₀ y (9 * G.n + 50 * G.m + 2) ∧
      CtxInv G y ∧
      Inv G.m ((List.finRange G.n).foldl (fun a u => (G.adj u).foldl (step · u) a) a₀)
        y.mem (y.regs ok) := by
  have hlin : Fits w (2 * G.n + 2 * G.m + 32) := G.fits_of_linear hfit le_rfl
  let pref (k : ℕ) : α :=
    ((List.finRange G.n).take k).foldl (fun a u => (G.adj u).foldl (step · u) a) a₀
  wram_loop_potential
    (fun y => y.regs u ≤ G.n ∧ CtxInv G y ∧
      Inv (G.offset (y.regs u)) (pref (y.regs u)) y.mem (y.regs ok))
    potential (fun y => 9 * (G.n - y.regs u) + 50 * (G.m - G.offset (y.regs u)))
  · exact ⟨by omega, hx₀, by simpa [pref, hu₀, Instance.offset, CSR.offset] using hInv₀⟩
  · intro v m ⟨hu_le, hy_ctx, hinv⟩ hc
    set y := Data.havoc _ x₀ v m
    set k := y.regs u
    have hy_u : y.regs u = k := rfl
    have hk_lt : k < G.n := by simpa only [hy_ctx.hnv] using hc
    set u₀ : Fin G.n := ⟨k, hk_lt⟩
    have hoff1 : y.mem (3 + k + 1) = G.offset k + (G.adj u₀).length := by
      rw [Nat.add_assoc, hy_ctx.offset_eq hk_lt, G.offset_succ hk_lt]
    wram_exec * [scanVertexPrep, hy_u, hy_ctx.offset_eq hk_lt.le, hoff1]
    wram_loop_count
      (fun r z => G.offset k ≤ r ∧ CtxInv G z ∧ z.regs u = k ∧
        Inv r (((G.adj u₀).take (r - G.offset k)).foldl (step · u₀) (pref k)) z.mem (z.regs ok))
      limit (G.offset k + (G.adj u₀).length) cost 48 [Nat.sub_self, Nat.add_sub_cancel_left]
    · exact ⟨le_rfl, by struct_frame hy_ctx, by wram_simp [hy_u],
        by simpa only [y, Data.havoc_mem, Nat.sub_self, List.take_zero, List.foldl_nil] using hinv⟩
    · intro r hr v' m' hj_r ⟨hr_ge, hz_ctx, hz_u, hz_inv⟩
      set i := r - G.offset k
      have hi : i < (G.adj u₀).length := by omega
      have hr_eq : r = G.offset u₀ + i := (Nat.add_sub_of_le hr_ge).symm
      wram_call (hstep u₀ i hi _ _ hz_ctx hz_u (hj_r.trans hr_eq)
        (by simpa only [Data.havoc_mem, hr_eq] using hz_inv)) framed [hpres_j, hpres_u, hpres_jEnd]
        with v'' m'' ⟨hs_ctx, hs_inv⟩
      have hj_lt_m := G.offset_add_lt_m u₀ hi
      wram_exec * [hj_r]
      refine ⟨by wram_simp, by omega, by struct_frame hs_ctx, by wram_simp [hz_u], ?_⟩
      simpa only [hr_eq, show G.offset u₀ + i + 1 - G.offset k = i + 1 by dsimp only [u₀]; omega,
        List.take_succ_eq_append_getElem hi, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Data.set_mem, Data.havoc_mem, Data.set_regs_of_ne (by decide : ok ≠ j)] using hs_inv
    · intro v' m' _ ⟨_, hs_ctx, hs_u, hs_inv⟩
      wram_exec * [hs_u]
      have hoff_succ := G.offset_succ hk_lt
      have hoff_le : G.offset k + (G.adj u₀).length ≤ G.m :=
        hoff_succ ▸ G.offset_n ▸ G.offset_mono (Nat.succ_le_of_lt hk_lt)
      refine ⟨⟨by wram_simp; omega, by struct_frame hs_ctx, ?_⟩, ?_⟩
      · simpa only [pref,
          List.take_succ_eq_append_getElem (by simpa using hk_lt : k < (List.finRange G.n).length),
          List.foldl_append, List.foldl_cons, List.foldl_nil, List.getElem_finRange, Fin.cast_mk,
          List.take_length, Data.set_regs_self, Data.set_mem, Data.havoc_mem,
          Data.set_regs_of_ne (by decide : ok ≠ u), hoff_succ] using hs_inv
      · wram_simp [Nat.add_sub_cancel_left, hoff_succ]
        change _ + _ + (9 * (G.n - (k + 1)) + 50 * (G.m - (G.offset k + (G.adj u₀).length))) ≤
          9 * (G.n - k) + 50 * (G.m - G.offset k)
        omega
  · intro v m ⟨hu_le, hy_ctx, hinv⟩ hstop
    have hu_eq := Nat.le_antisymm hu_le (not_lt.1 (by simpa only [hy_ctx.hnv] using hstop))
    refine ⟨by simp only [hu₀, Instance.offset, CSR.offset, List.take_zero, List.map_nil,
      List.sum_nil, Nat.sub_zero]; omega, hy_ctx, ?_⟩
    simpa only [hu_eq, G.offset_n, pref,
      List.take_of_length_le (show (List.finRange G.n).length ≤ G.n by simp)] using hinv

/-- `roundCode` executes one complete `round` in at most `9 * G.n + 50 * G.m + 3` instructions. -/
private theorem roundCode_spec (G : Instance) {w B : ℕ} (hfit : Fits w G.wordBound)
    (hB : B + G.m * G.maxAbsWeight ≤ G.n * G.m * G.maxAbsWeight)
    {d : Fin G.n → WithTop ℤ} (hd_mag : MagBounded B d)
    {x : Data (21 + 9)} (hx : CtxInv G x) (hd : DistRep G d x.mem) :
    ∃ y, ExecWithin w roundCode x y (9 * G.n + 50 * G.m + 3) ∧ CtxInv G y ∧
      DistRep G (Lean.BellmanFord.round G.adj (List.finRange G.n) d) y.mem := by
  wram_exec * [roundCode, scanVertexCode, relaxEdgeLoop]
  wram_call (allEdgesLoop_spec G hfit relaxEdgeCode (by decide) (by decide) (by decide)
    (fun k d₀ mem _ => MagBounded (B + k * G.maxAbsWeight) d₀ ∧ DistRep G d₀ mem)
    (fun d₀ u₀ e => relax d₀ u₀ e.1 e.2)
    (fun u₀ i hi d₀ z hz_ctx hz_u hz_j ⟨hmag, hdz⟩ => by
      have hBi : B + (G.offset u₀ + i) * G.maxAbsWeight ≤ G.n * G.m * G.maxAbsWeight := by
        have := Nat.mul_le_mul_right G.maxAbsWeight (G.offset_add_lt_m u₀ hi).le
        omega
      obtain ⟨y, hy_ex, hy_ctx, hy_d⟩ :=
        relaxEdgeCode_spec G hfit u₀ hi (hmag.mono hBi) hz_ctx hdz hz_u hz_j
      refine ⟨y, hy_ex, hy_ctx, ?_, hy_d⟩
      simpa [Nat.add_mul, Nat.add_assoc] using
        magBounded_relax hmag u₀ _ (G.natAbs_le_maxAbsWeight (List.getElem_mem hi)))
    d (by struct_frame) (by wram_simp) ⟨by simpa using hd_mag, hd⟩)
    with y ⟨hy_ctx, _, hy_d⟩
  exact ⟨by omega, hy_ctx, hy_d⟩

/-- `roundsCode` executes `G.n - 1` relaxation rounds, computing `distances`. -/
private theorem roundsCode_spec (G : Instance) {w : ℕ} (hfit : Fits w G.wordBound)
    {x : Data (21 + 9)} (hx : CtxInv G x) (hd : DistRep G (init G.source) x.mem) :
    ∃ y, ExecWithin w roundsCode x y ((G.n - 1) * (9 * G.n + 50 * G.m + 6) + 4) ∧
      CtxInv G y ∧ DistRep G (distances G.adj (List.finRange G.n) G.source) y.mem := by
  have hlin : Fits w (2 * G.n + 2 * G.m + 32) := G.fits_of_linear hfit le_rfl
  wram_exec * [roundsCode]
  wram_loop_count
    (fun k z => CtxInv G z ∧
      DistRep G ((Lean.BellmanFord.round G.adj (List.finRange G.n))^[k] (init G.source)) z.mem)
    limit (G.n - 1) cost (9 * G.n + 50 * G.m + 4)
  · exact ⟨by struct_frame, hd⟩
  · intro k hk v m hrnd ⟨hz_ctx, hz_d⟩
    have hmul : (k + 1) * (G.m * G.maxAbsWeight) ≤ G.n * (G.m * G.maxAbsWeight) :=
      Nat.mul_le_mul_right _ (by omega)
    wram_call (roundCode_spec G hfit (B := k * (G.m * G.maxAbsWeight)) (by grind)
      (Nat.zero_add _ ▸ magBounded_iterate_round G k (magBounded_init G.source)) ..)
      framed [hz_ctx, hz_d] with v₁ m₁ ⟨hctx₁, hd₁⟩
    wram_exec * [hrnd]
    exact ⟨by wram_simp *, by struct_frame hctx₁,
      by simpa only [Function.iterate_succ_apply', Data.set_mem, Data.havoc_mem] using hd₁⟩
  · intro v m _ ⟨hz_ctx, hz_d⟩
    exact ⟨by wram_simp [Nat.sub_zero, Nat.add_assoc]; omega, hz_ctx,
      by simpa only [distances, List.length_finRange] using hz_d⟩

/-- `checkEdgeCode` tests `d v ≤ d u + c` without writing memory. -/
private theorem checkEdgeCode_spec (G : Instance) {w : ℕ} (hfit : Fits w G.wordBound)
    (u₀ : Fin G.n) {i : ℕ} (hi : i < (G.adj u₀).length) {d : Fin G.n → WithTop ℤ}
    (hd_mag : MagBounded (G.n * G.m * G.maxAbsWeight) d) (b₀ : Bool)
    {x : Data (21 + 9)} (hx : CtxInv G x) (hd : DistRep G d x.mem)
    (hu : x.regs u = u₀.val) (hj : x.regs j = G.offset u₀ + i) (hok : x.regs ok = b₀.toNat) :
    ∃ y, ExecWithin w checkEdgeCode x y 47 ∧ y.mem = x.mem ∧
      y.regs ok = (b₀ && decide (d (G.adj u₀)[i].1 ≤ d u₀ + (G.adj u₀)[i].2)).toNat := by
  refine WP.exists_execWithin ?_
  unfold checkEdgeCode
  wram_call (testImproveCode_spec G hfit u₀ hi hd_mag hx hd hu hj) framed
    with v m ⟨rfl, hres, -, -⟩
  by_cases himp : d u₀ + (G.adj u₀)[i].2 < d (G.adj u₀)[i].1
  · wram_exec * [show v Signed.result = 1 by simpa [himp] using hres]
    exact ⟨by wram_simp,
      by wram_simp [decide_eq_false (not_le.2 himp), Bool.and_false, Bool.toNat_false]⟩
  · wram_exec * [show v Signed.result = 0 by simpa [himp] using hres]
    exact ⟨by wram_simp, by wram_simp * [decide_eq_true (not_lt.1 himp), Bool.and_true]⟩

/-- `checkCode` computes `check G.adj (List.finRange G.n) d` in `ok` without writing memory. -/
private theorem checkCode_spec (G : Instance) {w : ℕ} (hfit : Fits w G.wordBound)
    {d : Fin G.n → WithTop ℤ} (hd_mag : MagBounded (G.n * G.m * G.maxAbsWeight) d)
    {x : Data (21 + 9)} (hx : CtxInv G x) (hd : DistRep G d x.mem) :
    ∃ y, ExecWithin w checkCode x y (9 * G.n + 50 * G.m + 4) ∧ y.mem = x.mem ∧
      y.regs ok = (check G.adj (List.finRange G.n) d).toNat := by
  wram_exec * [checkCode, checkVertexCode, checkEdgeLoop]
  wram_call (allEdgesLoop_spec G hfit checkEdgeCode (by decide) (by decide) (by decide)
    (fun _ b₀ mem okVal => mem = x.mem ∧ okVal = b₀.toNat)
    (fun b₀ u₀ e => b₀ && decide (d e.1 ≤ d u₀ + e.2))
    (fun u₀ _ hi _ z hz_ctx hz_u hz_j ⟨hz_mem, hz_ok⟩ => by
      obtain ⟨y, hy_ex, hy_mem, hy_ok⟩ :=
        checkEdgeCode_spec G hfit u₀ hi hd_mag _ hz_ctx (hz_mem ▸ hd) hz_u hz_j hz_ok
      exact ⟨y, hy_ex, by struct_frame, hy_mem.trans hz_mem, hy_ok⟩)
    true (by struct_frame) (by wram_simp) ⟨rfl, by wram_simp [Bool.toNat_true]⟩)
    with y ⟨_, hy_mem, hy_ok⟩
  exact ⟨by omega, hy_mem, by simpa [check, foldl_and_eq_and_all] using hy_ok⟩

/-! ### Main Word-RAM theorems -/

/-- Structured execution of `solver` leaves `outAddrBase` in `outBase` and `answerWords G` in
`outputList y.mem outAddrBase` within `64 * G.n * (G.n + G.m) - 1` instructions. -/
theorem solver_spec (G : Instance) {w : ℕ} (hfit : Fits w G.wordBound) :
    ∃ y, ExecWithin w solver (Data.init G.encode) y (64 * G.n * (G.n + G.m) - 1) ∧
      y.regs outBase = G.outAddrBase ∧ outputList y.mem (y.regs outBase) = answerWords G := by
  refine WP.exists_execWithin ?_
  unfold solver
  wram_call (setupCode_spec G hfit) with y₁ hy₁_ctx
  wram_call (initCode_spec G hfit hy₁_ctx) with y₂ ⟨hy₂_ctx, hy₂_d⟩
  wram_call (roundsCode_spec G hfit hy₂_ctx hy₂_d) with y₃ ⟨hy₃_ctx, hy₃_d⟩
  set dStar := distances G.adj (List.finRange G.n) G.source
  have hdStar_mag : MagBounded (G.n * G.m * G.maxAbsWeight) dStar :=
    (show MagBounded ((G.n - 1) * (G.m * G.maxAbsWeight)) dStar by
      simpa only [dStar, distances, List.length_finRange, Nat.zero_add] using
        magBounded_iterate_round G (G.n - 1) (magBounded_init G.source)).mono
      (Nat.mul_assoc G.n _ _ ▸ Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  wram_call (checkCode_spec G hfit hdStar_mag hy₃_ctx hy₃_d) framed with v₄ m₄ ⟨rfl, hy₄_ok⟩
  have htime : 11 + (5 * G.n + 5 + ((G.n - 1) * (9 * G.n + 50 * G.m + 6) + 4 +
      (9 * G.n + 50 * G.m + 4 + 3))) ≤ 64 * G.n * (G.n + G.m) - 1 := by
    have hmul : (G.n - 1) * (9 * G.n + 50 * G.m + 6) + (9 * G.n + 50 * G.m + 6) =
        G.n * (9 * G.n + 50 * G.m + 6) := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel G.n_pos]
    grind [G.n_pos, Nat.le_mul_self G.n, Nat.le_mul_of_pos_left G.m G.n_pos]
  cases hchk : check G.adj (List.finRange G.n) dStar
  · wram_exec * [finishCode, show v₄ ok = 0 by simpa [hchk] using hy₄_ok]
    exact ⟨by wram_simp *,
      by wram_simp *; simp [outputList_eq_iff, answerWords, bellmanFord, dStar, hchk,
        Block.holdsList_nil]⟩
  · wram_exec * [finishCode, show v₄ ok = 1 by simpa [hchk] using hy₄_ok]
    refine ⟨by wram_simp *, ?_⟩
    have hans : answerWords G = (List.finRange G.n).map fun v => encodeDist (dStar v) := by
      simp [answerWords, bellmanFord, dStar, hchk]
    wram_simp * [outputList_eq_iff, hans, Data.write_mem]
    simp only [Function.update_self, List.length_map, List.length_finRange, true_and,
      Block.HoldsList]
    intro i
    simpa [Block.read, Function.update_of_ne
        (by wram_omega : G.outAddrBase + 1 + i.val ≠ G.outAddrBase)] using
      hy₃_d ⟨i.val, by simpa only [List.length_map, List.length_finRange] using i.isLt⟩

/-- **Bellman–Ford on the word RAM (`O(|V|(|V| + |E|))`).** At every word width `w` with
`Fits w G.wordBound`, `program` halts within `64 * G.n * (G.n + G.m)` instructions (including the
final `halt`) and outputs `answerWords G`: `[]` if and only if a negative cycle is reachable from
`G.source`, and the encoded shortest-path distances `[encodeDist (d 0), …, encodeDist (d (n - 1))]`
otherwise. -/
theorem program_spec (G : Instance) {w : ℕ} (hfit : Fits w G.wordBound) :
    ∃ steps ≤ 64 * G.n * (G.n + G.m),
      ExecutesList w program (State.init G.encode) (answerWords G) steps := by
  obtain ⟨y, ⟨steps, hsteps, hexec⟩, hyout, hylist⟩ := solver_spec G hfit
  have hlen := length_answerWords_le G
  have hpos : 1 ≤ 64 * G.n * (G.n + G.m) :=
    Nat.mul_pos (Nat.mul_pos (by decide) G.n_pos) (Nat.add_pos_left G.n_pos G.m)
  exact ⟨steps + 1, by omega, hylist ▸ hexec.executesList outBase
    (hylist ▸ hyout ▸ G.fits_of_linear hfit (by wram_omega))⟩

/-- Fixed-program `Program.ComputesListInTime` certificate for Word-RAM Bellman–Ford. -/
theorem computesListInTime_program :
    program.ComputesListInTime (fun _ G => G.encode)
      (fun G _ => 64 * G.n * (G.n + G.m))
      (fun G w => Fits w G.wordBound)
      answerWords := fun G _ hfit _ =>
  let ⟨steps, hle, hex⟩ := program_spec G hfit
  ⟨steps, hex, hle⟩

/-- `program` does not read the word width (`width%`). -/
theorem not_readsWidth_program : ¬ program.ReadsWidth :=
  Code.not_readsWidth_program (by decide +kernel) outBase

/-- `program` is deterministic (`rand`-free). -/
theorem isRandFree_program : program.IsRandFree :=
  show (solver.program outBase).IsRandFree from Code.isRandFree_program.2 (by decide +kernel)

end Cslib.Algorithms.WordRAM.BellmanFord
