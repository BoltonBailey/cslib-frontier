/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.FineGrained.GraphProblems
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.List.GetD

/-!
# Bipartite Permutation Independent Set and the block-sorting reduction from 3-coloring

This module defines the `$2n \times 2n$ Bipartite Permutation Independent Set` problem and
formalizes the reduction from 3-coloring behind the Lokshtanov–Marx–Saurabh lower bound
[LokshtanovMarxSaurabh2018, Theorem 2.11], as used in Ilango's reduction to partial-function MCSP
[Ilango2020FOCS, Section III.B, p. 427; ECCC TR20-183, Section 3, Theorem 10, p. 20]: if for every
$\delta > 0$ `BipartitePermutationIndependentSet` is decidable within time $2^{\delta n \log_2 n}$
times a polynomial, then for every $\delta > 0$ `ThreeColoring` is decidable within time
$2^{\delta |V|}$ times a polynomial
(`DecidableInSubexpTime.threeColoring_of_bipartitePermutationIndependentSet`). As in
`DecidableInSubexpTime`, the machine and the polynomial may depend on $\delta$.
The source uses this transfer under the exponential time hypothesis, which
`Cslib.Complexity.CountingNativeEndpoint.not_ETH` refutes in this model.

Under the Satisfiability Hypothesis (`Cslib.Complexity.SH`), the threshold-table reduction
rules out fixed powers below one in the exponent of the running time for both encodings.
On a 3-coloring input with `|V|` vertices, its threshold tables use `O((|V| + 1) ^ (3/4))` bits.

## Formulations and faithfulness

Two equivalent presentations appear in the literature:

1. **Ilango's directed pair formulation** [Ilango2020FOCS, Section III.B, p. 427; ECCC TR20-183,
   Section 3, Theorem 10, p. 20]: an instance `G : BipartitePermutationGraph` consists of a
   parameter $n = G.n$ and a list `G.edges` of directed edges $((u_1, u_2), (v_1, v_2))$ on
   $[n] \times [n]$. It is a yes-instance (`G ∈ BipartitePermutationIndependentSet`) when there
   exist two permutations $\pi_1, \pi_2 \in S_n$ (`Equiv.Perm (Fin G.n)`) such that for no edge
   $((u_1, u_2), (v_1, v_2)) \in G.\text{edges}$ do we simultaneously have $\pi_1(u_1) = u_2$ and
   $\pi_2(v_1) = v_2$ (`BipartitePermutationGraph.Satisfies`).
2. **Lokshtanov–Marx–Saurabh's undirected bipartite permutation formulation**
   [LokshtanovMarxSaurabh2018, Section 2.2, Theorem 2.11]: a single permutation
   $\pi \in S_{2n}$ (`Equiv.Perm (Fin (2 * G.n))`) preserves the two blocks $[0, n)$ and
   $[n, 2n)$ (`BipartitePermutationGraph.IsBlockPreserving`) and avoids every undirected conflict
   between $(u_1, u_2)$ in the first half and $(n + v_1, n + v_2)$ in the second half
   (`BipartitePermutationGraph.SatisfiesUndirected`).

`BipartitePermutationGraph.exists_satisfies_iff_exists_satisfiesUndirected` and
`BipartitePermutationIndependentSet.mem_iff_exists_satisfiesUndirected` prove that the two
formulations define the exact same language.

## Proof of the subexponential transfer

To prove the transfer behind [LokshtanovMarxSaurabh2018, Theorem 2.11], this library gives a direct
Turing reduction from `ThreeColoring` on $N$-vertex graphs to subexponentially many instances of
`BipartitePermutationIndependentSet` of parameter $n = \Theta(N / \log N)$, for which
$n \log_2 n \le 10 N + 5$ (`BipartitePermutationIndependentSet.fst_bpisOfColoring_mul_log_le`),
using a library proof based on monotone threshold enumeration (`Tuple.sort` and
`Tuple.lt_card_le_iff_apply_le_of_monotone`):

* Partition the $N$ vertices into $n = \lfloor N / b \rfloor + 1$ blocks of size
  $b = \lfloor (\log_2 N) / 4 \rfloor + 1$, so that $n \log_2 n \le 10 N + 5$
  (`BipartitePermutationIndependentSet.fst_bpisOfColoring_mul_log_le`).
* A 3-coloring of a block is encoded by $2b$ bits as a number below $B = 2^{2b} = 4^b$, so a
  3-coloring of the graph induces a tuple $a : \mathrm{Fin}\, n \to \mathrm{Fin}\, B$.
* By `Tuple.sort`, any tuple $a : \mathrm{Fin}\, n \to \mathrm{Fin}\, B$ factors as
  $a = \beta \circ \pi$ where $\beta = a \circ \mathrm{Tuple.sort}\, a$ is monotone nondecreasing
  and $\pi = (\mathrm{Tuple.sort}\, a)^{-1} \in S_n$.
* A monotone function $\beta : \mathrm{Fin}\, n \to \mathrm{Fin}\, B$ is uniquely determined by the
  $B$ threshold counts $t_v = |\{j < n \mid \beta(j) \le v\}| \in \{0, \ldots, n\}$ via
  `Tuple.lt_card_le_iff_apply_le_of_monotone`, encoded in $B \cdot (\lfloor \log_2 n \rfloor + 1) =
  o(N)$ bits.
* Branching over all $2^{B \cdot (\lfloor \log_2 n \rfloor + 1)} = 2^{o(N)}$ threshold encodings
  and querying a decider for `BipartitePermutationIndependentSet` within time
  $2^{\delta n \log_2 n}$ times a polynomial decides `ThreeColoring` within time
  $2^{(1 / M + 10 \delta) N}$ times a polynomial, for every $M \ge 1$
  (`BipartitePermutationIndependentSet.decidableInExpTime_ThreeColoring_of_bpis`).

## Main definitions

* `Cslib.Complexity.BipartitePermutationGraph`: instance $(n, E)$ of parameter $n$ and directed
  pair-edges $E$.
* `Cslib.Complexity.encBipartitePermutationGraph`,
  `Cslib.Complexity.encBipartitePermutationGraphBinary`: unary and binary encodings.
* `Cslib.Complexity.BipartitePermutationGraph.Satisfies`: Ilango's two-permutation predicate.
* `Cslib.Complexity.BipartitePermutationGraph.IsBlockPreserving`,
  `Cslib.Complexity.BipartitePermutationGraph.SatisfiesUndirected`: Lokshtanov–Marx–Saurabh's
  block-preserving single-permutation predicate on $\mathrm{Fin}\,(2n)$.
* `Cslib.Complexity.BipartitePermutationIndependentSet`: the language of satisfiable instances.
* `Cslib.Complexity.BipartitePermutationIndependentSet.searchBits`,
  `Cslib.Complexity.BipartitePermutationIndependentSet.bpisOfColoring`: threshold-table bit length
  and the block-sorting reduction from `ThreeColoring`.

## Main results

* `Cslib.Complexity.BipartitePermutationGraph.exists_satisfies_iff_exists_satisfiesUndirected`,
  `Cslib.Complexity.BipartitePermutationIndependentSet.mem_iff_exists_satisfiesUndirected`:
  equivalence of Ilango's and Lokshtanov–Marx–Saurabh's formulations.
* `Cslib.Complexity.BipartitePermutationIndependentSet.mem_ThreeColoring_iff_exists_bpisOfColoring`:
  correctness of the block-sorting reduction from `ThreeColoring` to
  `BipartitePermutationIndependentSet`.
* `Cslib.Complexity.BipartitePermutationIndependentSet.decidableInExpTime_ThreeColoring_of_bpis`,
  `Cslib.Complexity.DecidableInSubexpTime.threeColoring_of_bipartitePermutationIndependentSet`:
  exponential- and subexponential-time transfers from `BipartitePermutationIndependentSet` in
  $n \log_2 n$ to `ThreeColoring` in $|V|$ along the block-sorting reduction
  ([LokshtanovMarxSaurabh2018, Theorem 2.11]; [Ilango2020FOCS, Section III.B, p. 427; ECCC
  TR20-183, Section 3, Theorem 10, p. 20]).

## References

* [R. Ilango, *Constant Depth Formula and Partial Function Versions of MCSP are
  Hard*][Ilango2020FOCS]
* [D. Lokshtanov, D. Marx, S. Saurabh, *Lower bounds based on the Exponential Time
  Hypothesis*][LokshtanovMarxSaurabh2011]
* [D. Lokshtanov, D. Marx, S. Saurabh, *Slightly Superexponential Parameterized
  Problems*][LokshtanovMarxSaurabh2018]
-/

namespace Cslib.Complexity

open Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

public section

/-! ### Problem definitions and equivalence of formulations -/

/-- An instance of `$2n \times 2n$ Bipartite Permutation Independent Set`
[Ilango2020FOCS, Section III.B, p. 427; ECCC TR20-183, Section 3, Theorem 10, p. 20]: a parameter
`n` together with a list of directed conflict `edges` $((u_1, u_2), (v_1, v_2))$ between vertex
pairs in $[n] \times [n]$. -/
structure BipartitePermutationGraph where
  /-- The block size parameter $n$ of the $2n \times 2n$ bipartite permutation graph. -/
  n : ℕ
  /-- Directed conflict edges $((u_1, u_2), (v_1, v_2))$ between pairs in $[n] \times [n]$. -/
  edges : List ((ℕ × ℕ) × (ℕ × ℕ))
  deriving @[expose] DecidableEq, Inhabited

/-- Unary encoding of a `BipartitePermutationGraph`, encoding `(n, edges)` in field order as
`encProd encUnary (encList (encProd (encProd encUnary encUnary) (encProd encUnary encUnary)))`,
matching Ilango's presentation in which the graph has $O(n^2)$ vertices and coordinates are bounded
by $n$ [Ilango2020FOCS, Section III.B, p. 427; ECCC TR20-183, Section 3, p. 20]. -/
enc_structure encBipartitePermutationGraph : BipartitePermutationGraph where
  n : encUnary,
  edges : (encList (encProd (encProd encUnary encUnary) (encProd encUnary encUnary)))

/-- Binary encoding of a `BipartitePermutationGraph`, encoding `(n, edges)` in field order as
`encProd encNat (encList (encProd (encProd encNat encNat) (encProd encNat encNat)))`. -/
enc_structure encBipartitePermutationGraphBinary : BipartitePermutationGraph where
  n : encNat,
  edges : (encList (encProd (encProd encNat encNat) (encProd encNat encNat)))

namespace BipartitePermutationGraph

/-- **Ilango's directed satisfaction predicate** [Ilango2020FOCS, Section III.B, p. 427; ECCC
TR20-183, Section 3, Theorem 10, p. 20]: two permutations $\pi_1, \pi_2 \in S_n$ satisfy $G$ when
for no edge $((u_1, u_2), (v_1, v_2)) \in G.\text{edges}$ with coordinates below $n = G.n$ do we
have both $\pi_1(u_1) = u_2$ and $\pi_2(v_1) = v_2$. -/
@[expose] def Satisfies (G : BipartitePermutationGraph) (π₁ π₂ : Equiv.Perm (Fin G.n)) : Prop :=
  ∀ u₁ u₂ v₁ v₂, ((u₁, u₂), (v₁, v₂)) ∈ G.edges →
    ∀ (hu₁ : u₁ < G.n) (hu₂ : u₂ < G.n) (hv₁ : v₁ < G.n) (hv₂ : v₂ < G.n),
      π₁ ⟨u₁, hu₁⟩ = ⟨u₂, hu₂⟩ → π₂ ⟨v₁, hv₁⟩ ≠ ⟨v₂, hv₂⟩

/-- A permutation of $\mathrm{Fin}\,(2n)$ is **block-preserving** when it maps the first half
$[0, n)$ to $[0, n)$ (and hence the second half $[n, 2n)$ to $[n, 2n)$)
[LokshtanovMarxSaurabh2018, Theorem 2.11]. -/
@[expose] def IsBlockPreserving {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) : Prop :=
  ∀ i : Fin (2 * n), i.val < n ↔ (π i).val < n

/-- **Lokshtanov–Marx–Saurabh's undirected bipartite satisfaction predicate**
[LokshtanovMarxSaurabh2018, Section 2.2, Theorem 2.11]: a single permutation
$\pi \in S_{2n}$ preserves the two blocks $[0, n)$ and $[n, 2n)$ and for no conflict edge
$((u_1, u_2), (v_1, v_2)) \in G.\text{edges}$ between the two blocks do we have both
$\pi(u_1) = u_2$ and $\pi(n + v_1) = n + v_2$. -/
@[expose] def SatisfiesUndirected (G : BipartitePermutationGraph)
    (π : Equiv.Perm (Fin (2 * G.n))) : Prop :=
  IsBlockPreserving π ∧
    ∀ u₁ u₂ v₁ v₂, ((u₁, u₂), (v₁, v₂)) ∈ G.edges →
      ∀ (hu₁ : u₁ < G.n) (_hu₂ : u₂ < G.n) (hv₁ : v₁ < G.n) (_hv₂ : v₂ < G.n),
        (π ⟨u₁, by omega⟩).val = u₂ → (π ⟨G.n + v₁, by omega⟩).val ≠ G.n + v₂

theorem IsBlockPreserving.symm {n : ℕ} {π : Equiv.Perm (Fin (2 * n))}
    (hπ : IsBlockPreserving π) : IsBlockPreserving π.symm := fun i => by
  simpa only [π.apply_symm_apply] using (hπ (π.symm i)).symm

/-- The block-splitting equivalence $\mathrm{Fin}\, n \oplus \mathrm{Fin}\, n \simeq
\mathrm{Fin}\,(2n)$. -/
private def blockEquiv (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
  finSumFinEquiv.trans (finCongr (two_mul n).symm)

/-- Combining two permutations $\pi_1, \pi_2 \in S_n$ on the two halves of $\mathrm{Fin}\,(2n)$. -/
def combinePerm {n : ℕ} (π₁ π₂ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (2 * n)) :=
  (blockEquiv n).permCongr (Equiv.Perm.sumCongr π₁ π₂)

@[simp] theorem combinePerm_inl {n : ℕ} (π₁ π₂ : Equiv.Perm (Fin n)) (i : Fin n) :
    (combinePerm π₁ π₂ ⟨i.val, by omega⟩).val = (π₁ i).val := by
  have h : (blockEquiv n).symm ⟨i.val, by omega⟩ = Sum.inl i :=
    (blockEquiv n).symm_apply_eq.2 (Fin.ext (by simp [blockEquiv]))
  rw [combinePerm, Equiv.permCongr_apply, h]
  simp [blockEquiv]

@[simp] theorem combinePerm_inr {n : ℕ} (π₁ π₂ : Equiv.Perm (Fin n)) (i : Fin n) :
    (combinePerm π₁ π₂ ⟨n + i.val, by omega⟩).val = n + (π₂ i).val := by
  have h : (blockEquiv n).symm ⟨n + i.val, by omega⟩ = Sum.inr i :=
    (blockEquiv n).symm_apply_eq.2 (Fin.ext (by simp [blockEquiv, add_comm]))
  rw [combinePerm, Equiv.permCongr_apply, h]
  simp [blockEquiv, add_comm]

theorem isBlockPreserving_combinePerm {n : ℕ} (π₁ π₂ : Equiv.Perm (Fin n)) :
    IsBlockPreserving (combinePerm π₁ π₂) := fun i => by
  by_cases h : i.val < n
  · rw [show i = ⟨(⟨i.val, h⟩ : Fin n).val, by omega⟩ from rfl, combinePerm_inl]
    exact ⟨fun _ => (π₁ _).isLt, fun _ => h⟩
  · rw [show i = ⟨n + (⟨i.val - n, by omega⟩ : Fin n).val, by omega⟩ from
      Fin.ext (by dsimp only; omega), combinePerm_inr]
    simp only
    omega

/-- Extracting the first-half permutation on $\mathrm{Fin}\, n$ from a block-preserving permutation
of $\mathrm{Fin}\,(2n)$. -/
def fstPerm {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (hπ : IsBlockPreserving π) :
    Equiv.Perm (Fin n) where
  toFun i := ⟨(π ⟨i.val, by omega⟩).val, (hπ ⟨i.val, by omega⟩).mp i.isLt⟩
  invFun i := ⟨(π.symm ⟨i.val, by omega⟩).val, (hπ.symm ⟨i.val, by omega⟩).mp i.isLt⟩
  left_inv i := by ext; simp [Fin.eta]
  right_inv i := by ext; simp [Fin.eta]

private def sndPermFun {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (hπ : IsBlockPreserving π)
    (i : Fin n) : Fin n :=
  ⟨(π ⟨n + i.val, by omega⟩).val - n, by
    have := mt (hπ ⟨n + i.val, by omega⟩).mpr (by simp)
    have := (π ⟨n + i.val, by omega⟩).isLt
    omega⟩

private theorem sndPermFun_left_inv {n : ℕ} {π : Equiv.Perm (Fin (2 * n))}
    (hπ : IsBlockPreserving π) (i : Fin n) :
    sndPermFun π.symm hπ.symm (sndPermFun π hπ i) = i := by
  have hge : ¬(π ⟨n + i.val, by omega⟩).val < n := mt (hπ _).mpr (by simp)
  have heq : (⟨n + ((π ⟨n + i.val, by omega⟩).val - n), by omega⟩ : Fin (2 * n)) =
      π ⟨n + i.val, by omega⟩ := Fin.ext (by dsimp only; omega)
  exact Fin.ext (by simp only [sndPermFun, heq, π.symm_apply_apply]; omega)

/-- Extracting the second-half permutation on $\mathrm{Fin}\, n$ from a block-preserving permutation
of $\mathrm{Fin}\,(2n)$. -/
def sndPerm {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (hπ : IsBlockPreserving π) :
    Equiv.Perm (Fin n) where
  toFun := sndPermFun π hπ
  invFun := sndPermFun π.symm hπ.symm
  left_inv := sndPermFun_left_inv hπ
  right_inv := sndPermFun_left_inv hπ.symm

/-- **Equivalence of Ilango's and Lokshtanov–Marx–Saurabh's formulations**: an instance $G$ is
satisfied by a pair of permutations $\pi_1, \pi_2 \in S_n$ if and only if it is satisfied by a
block-preserving permutation $\pi \in S_{2n}$. -/
theorem exists_satisfies_iff_exists_satisfiesUndirected (G : BipartitePermutationGraph) :
    (∃ π₁ π₂ : Equiv.Perm (Fin G.n), G.Satisfies π₁ π₂) ↔
      ∃ π : Equiv.Perm (Fin (2 * G.n)), G.SatisfiesUndirected π := by
  constructor
  · rintro ⟨π₁, π₂, hG⟩
    refine ⟨combinePerm π₁ π₂, isBlockPreserving_combinePerm π₁ π₂,
      fun u₁ u₂ v₁ v₂ he hu₁ hu₂ hv₁ hv₂ h1 h2 => ?_⟩
    rw [combinePerm_inl π₁ π₂ ⟨u₁, hu₁⟩] at h1
    rw [combinePerm_inr π₁ π₂ ⟨v₁, hv₁⟩] at h2
    exact hG _ _ _ _ he hu₁ hu₂ hv₁ hv₂ (Fin.ext h1) (Fin.ext (Nat.add_left_cancel h2))
  · rintro ⟨π, hblock, hG⟩
    refine ⟨fstPerm π hblock, sndPerm π hblock,
      fun u₁ u₂ v₁ v₂ he hu₁ hu₂ hv₁ hv₂ h1 h2 => ?_⟩
    have hge : ¬(π ⟨G.n + v₁, by omega⟩).val < G.n := mt (hblock _).mpr (by simp)
    have h2' : (π ⟨G.n + v₁, by omega⟩).val - G.n = v₂ := congrArg Fin.val h2
    exact hG _ _ _ _ he hu₁ hu₂ hv₁ hv₂ (congrArg Fin.val h1) (by omega)

end BipartitePermutationGraph

/-- **$2n \times 2n$ Bipartite Permutation Independent Set**
[Ilango2020FOCS, Section III.B, p. 427; ECCC TR20-183, Section 3, Theorem 10, p. 20]
[LokshtanovMarxSaurabh2018, Section 2.2, Theorem 2.11]:
the set of instances $G = (n, E)$ admitting permutations $\pi_1, \pi_2 \in S_n$ that avoid all
conflict edges in $E$. -/
@[expose] def BipartitePermutationIndependentSet : Set BipartitePermutationGraph :=
  {G | ∃ π₁ π₂ : Equiv.Perm (Fin G.n), G.Satisfies π₁ π₂}

/-- Equivalence between the two-permutation bipartite formulation of the Bipartite Permutation
Independent Set problem and the single-permutation undirected formulation of
[LokshtanovMarxSaurabh2018, Section 2.2]. -/
theorem BipartitePermutationIndependentSet.mem_iff_exists_satisfiesUndirected
    (G : BipartitePermutationGraph) :
    G ∈ BipartitePermutationIndependentSet ↔
      ∃ π : Equiv.Perm (Fin (2 * G.n)), G.SatisfiesUndirected π :=
  G.exists_satisfies_iff_exists_satisfiesUndirected

/-! ### Three-coloring indexed by vertex positions -/

/-- Membership in `ThreeColoring` is equivalent to a proper 3-coloring of the vertex positions
`Fin G.1.length` with respect to `G.adjBool`. -/
theorem mem_ThreeColoring_iff_fin (G : Graph) :
    G ∈ ThreeColoring ↔ ∃ f : Fin G.vertices.length → Fin 3,
      ∀ p q : Fin G.vertices.length, G.adjBool G.vertices[p] G.vertices[q] = true → f p ≠ f q := by
  classical
  rw [ThreeColoring, mem_KColoring_iff]
  constructor
  · rintro ⟨c, hc, hadj⟩
    exact ⟨fun p => ⟨c G.vertices[p], hc _ (List.getElem_mem p.isLt)⟩, fun p q hpq h =>
      hadj _ (List.getElem_mem p.isLt) _ (List.getElem_mem q.isLt)
        ((Graph.adjBool_eq_true_iff _ _ _).mp hpq) (congrArg Fin.val h)⟩
  · rintro ⟨f, hf⟩
    refine ⟨fun u =>
        if hu : u ∈ G.vertices then
          (f ⟨G.vertices.idxOf u, List.idxOf_lt_length_iff.2 hu⟩).val
        else 0,
      fun v hv => by simp [hv],
      fun u hu v hv huv h => ?_⟩
    simp only [hu, hv, ↓reduceDIte] at h
    exact hf ⟨G.vertices.idxOf u, List.idxOf_lt_length_iff.2 hu⟩
      ⟨G.vertices.idxOf v, List.idxOf_lt_length_iff.2 hv⟩
      (by simpa only [Fin.getElem_fin, List.getElem_idxOf, Graph.adjBool_eq_true_iff] using huv)
      (Fin.ext h)

/-! ### Block parameters and arithmetic bounds for the LMS reduction -/

namespace BipartitePermutationIndependentSet

/-- Block size $b = \lfloor (\log_2 N) / 4 \rfloor + 1$ for grouping $N$ vertices. -/
private def blockSize (N : ℕ) : ℕ := Nat.log 2 N / 4 + 1

/-- Number of $2b$-bit block-coloring assignments $B = 2^{2b} = 4^b$. -/
private def numAssignments (N : ℕ) : ℕ := 2 ^ (2 * blockSize N)

/-- Number of vertex blocks $n = \lfloor N / b \rfloor + 1$. -/
private def numBlocks (N : ℕ) : ℕ := N / blockSize N + 1

/-- Bit-width $L = \lfloor \log_2 n \rfloor + 1$ of each threshold count in $\{0, \ldots, n\}$. -/
private def wordLen (N : ℕ) : ℕ := Nat.log 2 (numBlocks N) + 1

/-- Total number of bits $K = B \cdot L$ in a threshold table. -/
def searchBits (N : ℕ) : ℕ := numAssignments N * wordLen N

private theorem div_blockSize_lt_numBlocks {N p : ℕ} (hp : p < N) :
    p / blockSize N < numBlocks N :=
  Nat.lt_succ_of_le (Nat.div_le_div_right hp.le)

private theorem numBlocks_le (N : ℕ) : numBlocks N ≤ N + 1 :=
  Nat.add_le_add_right (Nat.div_le_self N _) 1

private theorem log_numBlocks_le (N : ℕ) : Nat.log 2 (numBlocks N) ≤ 4 * blockSize N := by
  have hN : N < 2 ^ (4 * blockSize N) :=
    (Nat.lt_pow_succ_log_self Nat.one_lt_two N).trans_le
      (Nat.pow_le_pow_right two_pos (by simp only [blockSize]; omega))
  have hnb : numBlocks N < 2 ^ (4 * blockSize N + 1) := by
    have := numBlocks_le N
    rw [pow_succ]
    omega
  exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (Nat.succ_ne_zero _) hnb)

private theorem numBlocks_mul_log_le (N : ℕ) :
    numBlocks N * Nat.log 2 (numBlocks N) ≤ 10 * N + 5 := by
  have hdiv : N / blockSize N * blockSize N ≤ N := Nat.div_mul_le_self N (blockSize N)
  have hbs : blockSize N ≤ N + 1 :=
    Nat.add_le_add_right ((Nat.div_le_self _ _).trans (Nat.log_le_self 2 N)) 1
  calc numBlocks N * Nat.log 2 (numBlocks N)
      ≤ (N / blockSize N + 1) * (4 * blockSize N) := Nat.mul_le_mul_left _ (log_numBlocks_le N)
    _ ≤ 10 * N + 5 := by nlinarith

private theorem numAssignments_le (N : ℕ) : numAssignments N ≤ 4 * N + 4 := by
  have hpow : 2 ^ (2 * (Nat.log 2 N / 4)) ≤ N + 1 := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · exact (Nat.pow_le_pow_right two_pos (by omega)).trans
        ((Nat.pow_log_le_self 2 hN.ne').trans (Nat.le_succ N))
  have heq : numAssignments N = 4 * 2 ^ (2 * (Nat.log 2 N / 4)) := by
    simp only [numAssignments, blockSize, mul_add, pow_add]
    ring
  omega

private theorem searchBits_le_block_power (N : ℕ) :
    searchBits N ≤ 48 * (2 ^ (Nat.log 2 N / 4)) ^ 3 := by
  set k := Nat.log 2 N / 4
  have hA : numAssignments N = 4 * (2 ^ k) ^ 2 := by
    simp only [numAssignments, blockSize, k]
    rw [show 2 * (k + 1) = k * 2 + 2 by ring, pow_add, pow_mul]
    ring
  have hW : wordLen N ≤ 12 * 2 ^ k := by
    have := log_numBlocks_le N
    have := Nat.lt_two_pow_self (n := k + 1)
    simp only [wordLen, blockSize, k, pow_succ] at *
    omega
  calc searchBits N = numAssignments N * wordLen N := rfl
    _ ≤ 4 * (2 ^ k) ^ 2 * (12 * 2 ^ k) := hA ▸ Nat.mul_le_mul_left _ hW
    _ = 48 * (2 ^ k) ^ 3 := by ring

private theorem block_fourth_power_le (N : ℕ) (hN : N ≠ 0) :
    (2 ^ (Nat.log 2 N / 4)) ^ 4 ≤ N := by
  rw [← pow_mul, Nat.mul_comm]
  exact (Nat.pow_le_pow_right two_pos (by omega)).trans (Nat.pow_log_le_self 2 hN)

/-- **Sublinear search-exponent bound**: for every $M \ge 1$, the number of threshold bits is at
most $N / M + 48 \cdot (48 M)^3$. -/
theorem searchBits_le_div_add (N : ℕ) {M : ℕ} (hM : 0 < M) :
    searchBits N ≤ N / M + 48 * (48 * M) ^ 3 := by
  set s := 2 ^ (Nat.log 2 N / 4)
  have hSB : searchBits N ≤ 48 * s ^ 3 := searchBits_le_block_power N
  by_cases hs : s ≤ 48 * M
  · exact (hSB.trans (by gcongr)).trans (Nat.le_add_left _ _)
  · have hN0 : N ≠ 0 := by
      rintro rfl
      simp only [s, Nat.log_zero_right, Nat.zero_div, pow_zero] at hs
      omega
    have hmul : 48 * s ^ 3 * M ≤ N := by
      have : s ^ 4 ≤ N := block_fourth_power_le N hN0
      nlinarith
    exact (hSB.trans ((Nat.le_div_iff_mul_le hM).2 hmul)).trans (Nat.le_add_right _ _)

private theorem searchBits_le_three_quarters (N : ℕ) :
    (searchBits N : ℝ) ≤ ((48 : ℕ) : ℝ) * (N + 1 : ℝ) ^ (3 / 4 : ℝ) := by
  set s : ℕ := 2 ^ (Nat.log 2 N / 4)
  have hs : s ^ 4 ≤ N + 1 := by
    rcases eq_or_ne N 0 with rfl | hN
    · decide
    · exact (block_fourth_power_le N hN).trans (Nat.le_succ N)
  calc (searchBits N : ℝ) ≤ (48 : ℕ) * (s : ℝ) ^ 3 := by exact_mod_cast searchBits_le_block_power N
    _ = (48 : ℕ) * ((s : ℝ) ^ 4) ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_natCast (s : ℝ) 4, ← Real.rpow_mul (by positivity),
        show ((4 : ℕ) : ℝ) * (3 / 4) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    _ ≤ _ := by
      gcongr
      exact_mod_cast hs

/-! ### Block-coloring extraction, threshold decoding, and `bpisOfColoring` -/

/-- Extract the 2-bit color in $\{0, 1, 2, 3\}$ of local vertex offset $u$ from a block assignment
number $c$. -/
private def extractColor (c u : ℕ) : ℕ :=
  (c.testBit (2 * u)).toNat + 2 * (c.testBit (2 * u + 1)).toNat

/-- Check whether a block assignment number $c$ assigns a valid color in $\{0, 1, 2\}$ to every
offset $u < b$. -/
private def validAssignment (b c : ℕ) : Bool :=
  (List.range b).all fun u => decide (extractColor c u < 3)

/-- Decode the $v$-th threshold count from the binary digits of $r$, as an $L$-bit word capped at
$n$. -/
private def thresholdOf (n L r v : ℕ) : ℕ :=
  Cslib.BitString.boundedBinaryValue n (Cslib.BitString.listRow L v r.bits)

/-- Reconstruct the sorted block assignment $\beta(j) \in \{0, \ldots, B - 1\}$ at sorted position
$j$ from the decoded thresholds: $\beta(j)$ is the number of values $v < B - 1$ whose threshold
$t_v = |\{k < n \mid \beta(k) \le v\}|$ is at most $j$. -/
private def bucketOf (B n L r j : ℕ) : ℕ :=
  (List.range (B - 1)).countP fun v => decide (thresholdOf n L r v ≤ j)

/-- The color assigned to local offset $u$ by the $j$-th sorted bucket under threshold table $r$. -/
private def colorAt (N r j u : ℕ) : ℕ :=
  extractColor (bucketOf (numAssignments N) (numBlocks N) (wordLen N) r j) u

/-- Edges enforcing $\pi_1(i) = \pi_2(i)$ for all $i < n$. -/
private def consistencyEdges (n : ℕ) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (List.range n).flatMap fun i =>
    (List.range n).flatMap fun j₁ =>
      ((List.range n).filter fun j₂ => !decide (j₁ = j₂)).map fun j₂ => ((i, j₁), (i, j₂))

/-- Self-edges forbidding $\pi_1(i) = j$ when bucket $j$ is not a valid 3-coloring of a block. -/
private def invalidBucketEdges (N r : ℕ) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  let b := blockSize N
  let B := numAssignments N
  let n := numBlocks N
  let L := wordLen N
  (List.range n).flatMap fun i =>
    ((List.range n).filter fun j => !validAssignment b (bucketOf B n L r j)).map fun j =>
      ((i, j), (i, j))

/-- Test whether bucket pair $(j_1, j_2)$ creates a color conflict for vertex pair $(p, q)$. -/
private def innerConflictTest (N r p q j₁ j₂ : ℕ) : Bool :=
  let b := blockSize N
  let i₁ := p / b
  let u₁ := p % b
  let i₂ := q / b
  let u₂ := q % b
  (!decide (i₁ = i₂) || decide (j₁ = j₂)) &&
    decide (colorAt N r j₁ u₁ = colorAt N r j₂ u₂)

/-- Filtered second-bucket indices $j_2 < n$ that conflict with $(p, q, j_1)$. -/
private def innerConflictBuckets (N r p q j₁ : ℕ) : List ℕ :=
  (List.range (numBlocks N)).filter (innerConflictTest N r p q j₁)

/-- Conflict edges for a fixed vertex pair $(p, q)$ and first bucket index $j_1$. -/
private def innerConflictEdges (N r p q j₁ : ℕ) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  let b := blockSize N
  let i₁ := p / b
  let i₂ := q / b
  (innerConflictBuckets N r p q j₁).map fun j₂ =>
    ((i₁, j₁), (i₂, j₂))

/-- Conflict edges for a fixed vertex pair $(p, q)$ across all bucket pairs $(j_1, j_2)$. -/
private def pairConflictEdges (N r p q : ℕ) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (List.range (numBlocks N)).flatMap fun j₁ => innerConflictEdges N r p q j₁

/-- Conflict edges incident to vertex position $p$ across all adjacent vertex positions $q$. -/
private def vertexConflictEdges (H : Graph) (r p : ℕ) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  let N := H.vertices.length
  ((List.range N).filter fun q =>
      H.adjBool (H.vertices.getD p 0) (H.vertices.getD q 0)).flatMap fun q =>
    pairConflictEdges N r p q

/-- Edges forbidding adjacent vertices $p, q < N$ of $H$ from receiving the same color under the
block assignments selected by $\pi_1(p / b) = j_1$ and $\pi_2(q / b) = j_2$. -/
private def conflictEdges (H : Graph) (r : ℕ) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (List.range H.vertices.length).flatMap fun p => vertexConflictEdges H r p

/-- The instance of `BipartitePermutationIndependentSet` corresponding to a graph $H$ and a
threshold-table number $r$. -/
def bpisOfColoring (x : Graph × ℕ) : BipartitePermutationGraph :=
  let N := x.1.vertices.length
  ⟨numBlocks N, consistencyEdges (numBlocks N) ++ invalidBucketEdges N x.2 ++ conflictEdges x.1 x.2⟩

/-- **Parameter bound**: the output parameter $n = (\mathrm{bpisOfColoring}\,(H, r)).n$ satisfies
$n \log_2 n \le 10 |V| + 5$. -/
theorem fst_bpisOfColoring_mul_log_le (H : Graph) (r : ℕ) :
    (bpisOfColoring (H, r)).n * Nat.log 2 (bpisOfColoring (H, r)).n ≤ 10 * H.vertices.length + 5 :=
  numBlocks_mul_log_le H.vertices.length

@[simp] theorem bpisOfColoring_empty_zero :
    bpisOfColoring (⟨[], []⟩, 0) = ⟨1, [((0, 0), (0, 0))]⟩ := by
  decide

/-! ### Correctness of the reduction -/

open Finset in
/-- Every tuple $a : \mathrm{Fin}\, n \to \mathrm{Fin}\, B$ has a threshold number
$r < 2^{\mathrm{searchBits}\, N}$ from which `bucketOf` recovers the sorted tuple
$a \circ \mathrm{Tuple.sort}\, a$. -/
private theorem exists_bucketOf_eq_sort (N : ℕ)
    (a : Fin (numBlocks N) → Fin (numAssignments N)) :
    ∃ r < 2 ^ searchBits N, ∀ j : Fin (numBlocks N),
      bucketOf (numAssignments N) (numBlocks N) (wordLen N) r j.val =
        (a (Tuple.sort a j)).val := by
  let B := numAssignments N
  let n := numBlocks N
  let L := wordLen N
  let β : Fin n → Fin B := a ∘ Tuple.sort a
  have hβ_mono : Monotone (fun j : Fin n => (β j).val) := fun _ _ h => Tuple.monotone_sort a h
  let t (v : ℕ) : ℕ := #{i : Fin n | (β i).val ≤ v}
  have ht_le (v : ℕ) : t v ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have ht_lt (v : ℕ) : t v < 2 ^ L := (ht_le v).trans_lt (Nat.lt_pow_succ_log_self Nat.one_lt_two n)
  let w : List Bool := (List.range B).flatMap fun v => Cslib.BitString.binaryWord L (t v)
  have hw_len : w.length = searchBits N := by
    simp only [w, List.length_flatMap,
      List.map_congr_left fun v _ => Cslib.BitString.length_binaryWord (ht_lt v),
      List.map_const', List.length_range, List.sum_replicate, smul_eq_mul, searchBits, B, L]
  let r : ℕ := (BitVec.ofBoolListLE w).toNat
  have hr_bit (idx : ℕ) : r.bits.getD idx false = w.getD idx false := by
    change r.bits.getI idx = w.getD idx false
    rw [← Nat.testBit_eq_inth, BitVec.testBit_toNat, BitVec.getLsbD_ofBoolListLE]
  have hthresh (v : ℕ) (hv : v < B) : thresholdOf n L r v = t v := by
    have hrow : Cslib.BitString.listRow L v r.bits = Cslib.BitString.listRow L v w :=
      List.ext_getElem (by simp) fun i hi _ => by
        simp only [Cslib.BitString.length_listRow] at hi
        rw [Cslib.BitString.getElem_listRow hi, Cslib.BitString.getElem_listRow hi, hr_bit]
    have hflat : Cslib.BitString.listRow L v w = Cslib.BitString.binaryWord L (t v) := by
      have h' := Cslib.BitString.listRow_flatMap_append
        (fun u => Cslib.BitString.binaryWord L (t u)) (List.range B)
        (fun u _ => Cslib.BitString.length_binaryWord (ht_lt u)) [] v (by simpa using hv)
      simpa only [List.append_nil, List.getElem_range] using h'
    rw [thresholdOf, hrow, hflat, Cslib.BitString.boundedBinaryValue_eq,
      Cslib.BitString.binaryValue_binaryWord, Nat.min_eq_right (ht_le v)]
  refine ⟨r, by simpa only [r, hw_len] using BitVec.isLt (BitVec.ofBoolListLE w), fun j => ?_⟩
  have hβ_lt : (β j).val < B := (β j).isLt
  unfold bucketOf
  rw [List.countP_congr (q := fun v => decide (v < (β j).val)) fun v hv => by
    have hvB : v < B := (List.mem_range.mp hv).trans_le (Nat.sub_le _ _)
    have h : j.val < t v ↔ (β j).val ≤ v :=
      Tuple.lt_card_le_iff_apply_le_of_monotone (j := j) (a := v) hβ_mono
    rw [hthresh v hvB, decide_eq_true_eq, decide_eq_true_eq]
    omega]
  rw [show B - 1 = (β j).val + (B - 1 - (β j).val) by omega, List.range_add,
    List.countP_append, List.countP_eq_length.2 (by simp), List.countP_eq_zero.2 (by simp)]
  simp [β]

/-- Packing a vertex coloring $f : \mathrm{Fin}\, N \to \mathrm{Fin}\, 3$ into block assignment
numbers below $\mathrm{numAssignments}\, N$. -/
private theorem exists_block_assignments_of_coloring {N : ℕ} (f : Fin N → Fin 3) :
    ∃ a : Fin (numBlocks N) → Fin (numAssignments N),
      (∀ i : Fin (numBlocks N), validAssignment (blockSize N) (a i).val = true) ∧
      ∀ p : Fin N,
        extractColor (a ⟨p.val / blockSize N, div_blockSize_lt_numBlocks p.isLt⟩).val
          (p.val % blockSize N) = (f p).val := by
  set b := blockSize N
  let col (i u : ℕ) : ℕ := if h : i * b + u < N then (f ⟨i * b + u, h⟩).val else 0
  have hcol_lt (i u : ℕ) : col i u < 3 := by
    by_cases h : i * b + u < N <;> simp [col, h]
  let bitFn (i idx : ℕ) : Bool :=
    if idx % 2 = 0 then decide (col i (idx / 2) % 2 = 1) else decide (col i (idx / 2) / 2 = 1)
  let a (i : Fin (numBlocks N)) : Fin (numAssignments N) :=
    ⟨(BitVec.ofBoolListLE ((List.range (2 * b)).map (bitFn i.val))).toNat, by
      simpa only [List.length_map, List.length_range, numAssignments] using
        BitVec.isLt (BitVec.ofBoolListLE ((List.range (2 * b)).map (bitFn i.val)))⟩
  have hbit (i : Fin (numBlocks N)) (idx : ℕ) (hidx : idx < 2 * b) :
      (a i).val.testBit idx = bitFn i.val idx := by
    rw [BitVec.testBit_toNat, BitVec.getLsbD_ofBoolListLE,
      List.getD_eq_getElem _ _ (by simpa only [List.length_map, List.length_range] using hidx)]
    simp only [List.getElem_map, List.getElem_range]
  have hextract (i : Fin (numBlocks N)) (u : ℕ) (hu : u < b) :
      extractColor (a i).val u = col i.val u := by
    rw [extractColor, hbit i (2 * u) (by omega), hbit i (2 * u + 1) (by omega)]
    have hc := hcol_lt i.val u
    have h12 : (2 * u + 1) / 2 = u ∧ (2 * u + 1) % 2 = 1 := by omega
    simp only [bitFn, Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right _ two_pos, h12.1, h12.2,
      one_ne_zero]
    rcases hcol : col i.val u with _ | _ | _ | m <;> first | rfl | omega
  refine ⟨a, fun i => ?_, fun p => ?_⟩
  · simp only [validAssignment, List.all_eq_true, List.mem_range, decide_eq_true_eq]
    exact fun u hu => (hextract i u hu).symm ▸ hcol_lt i.val u
  · rw [hextract _ (p.val % b) (Nat.mod_lt _ (Nat.succ_pos _))]
    have hp : p.val / blockSize N * b + p.val % b = p.val := by
      dsimp only [b]
      rw [Nat.mul_comm, Nat.div_add_mod]
    simp only [col, hp, p.isLt, ↓reduceDIte, Fin.eta]

private theorem mem_consistencyEdges {n u₁ u₂ v₁ v₂ : ℕ} :
    ((u₁, u₂), (v₁, v₂)) ∈ consistencyEdges n ↔
      u₁ < n ∧ u₂ < n ∧ v₂ < n ∧ u₁ = v₁ ∧ u₂ ≠ v₂ := by
  simp only [consistencyEdges, List.mem_flatMap, List.mem_range, List.mem_map,
    List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, Prod.mk.injEq]
  grind

private theorem mem_invalidBucketEdges {N r u₁ u₂ v₁ v₂ : ℕ} :
    ((u₁, u₂), (v₁, v₂)) ∈ invalidBucketEdges N r ↔
      u₁ < numBlocks N ∧ u₂ < numBlocks N ∧ u₁ = v₁ ∧ u₂ = v₂ ∧
        validAssignment (blockSize N)
          (bucketOf (numAssignments N) (numBlocks N) (wordLen N) r u₂) = false := by
  simp only [invalidBucketEdges, List.mem_flatMap, List.mem_range, List.mem_map,
    List.mem_filter, Bool.not_eq_true', Prod.mk.injEq]
  grind

private theorem mem_conflictEdges {H : Graph} {r u₁ u₂ v₁ v₂ : ℕ} :
    ((u₁, u₂), (v₁, v₂)) ∈ conflictEdges H r ↔
      u₂ < numBlocks H.vertices.length ∧ v₂ < numBlocks H.vertices.length ∧
        ∃ p q : Fin H.vertices.length,
          H.adjBool H.vertices[p] H.vertices[q] = true ∧
            u₁ = p.val / blockSize H.vertices.length ∧ v₁ = q.val / blockSize H.vertices.length ∧
            (u₁ ≠ v₁ ∨ u₂ = v₂) ∧
            colorAt H.vertices.length r u₂ (p.val % blockSize H.vertices.length) =
              colorAt H.vertices.length r v₂ (q.val % blockSize H.vertices.length) := by
  simp only [conflictEdges, vertexConflictEdges, pairConflictEdges, innerConflictEdges,
    innerConflictBuckets, innerConflictTest, List.mem_flatMap, List.mem_range, List.mem_map,
    List.mem_filter, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨p, hp, q, ⟨hq, hadj⟩, j₁, hj₁, j₂, ⟨hj₂, hneq, hcol⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    exact ⟨hj₁, hj₂, ⟨p, hp⟩, ⟨q, hq⟩,
      by rwa [List.getD_eq_getElem _ _ hp, List.getD_eq_getElem _ _ hq] at hadj,
      rfl, rfl, hneq, hcol⟩
  · rintro ⟨hu₂, hv₂, p, q, hadj, rfl, rfl, hneq, hcol⟩
    exact ⟨p.val, p.isLt, q.val,
      ⟨q.isLt, by rwa [List.getD_eq_getElem _ _ p.isLt, List.getD_eq_getElem _ _ q.isLt]⟩,
      u₂, hu₂, v₂, ⟨hv₂, hneq, hcol⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-- **Equivalence of `ThreeColoring` and the `bpisOfColoring` search**: a graph $H$ is 3-colorable
if and only if some $r < 2^{\mathrm{searchBits}\, |V|}$ yields a satisfiable instance
`bpisOfColoring (H, r)`. -/
theorem mem_ThreeColoring_iff_exists_bpisOfColoring (H : Graph) :
    H ∈ ThreeColoring ↔
      ∃ r < 2 ^ searchBits H.vertices.length,
        bpisOfColoring (H, r) ∈ BipartitePermutationIndependentSet := by
  set N := H.vertices.length
  set b := blockSize N
  set n := numBlocks N
  rw [mem_ThreeColoring_iff_fin]
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨a, ha_valid, ha_col⟩ := exists_block_assignments_of_coloring f
    obtain ⟨r, hr_lt, hr_bucket⟩ := exists_bucketOf_eq_sort N a
    let π : Equiv.Perm (Fin n) := (Tuple.sort a).symm
    have hbucket (i : Fin n) :
        bucketOf (numAssignments H.vertices.length) (numBlocks H.vertices.length)
          (wordLen H.vertices.length) r (π i).val = (a i).val := by
      simpa [π] using hr_bucket (π i)
    refine ⟨r, hr_lt, π, π, fun u₁ u₂ v₁ v₂ he hu₁ hu₂ hv₁ hv₂ h1 h2 => ?_⟩
    have h1' : (π ⟨u₁, hu₁⟩).val = u₂ := congrArg Fin.val h1
    have h2' : (π ⟨v₁, hv₁⟩).val = v₂ := congrArg Fin.val h2
    simp only [bpisOfColoring, List.mem_append, mem_consistencyEdges, mem_invalidBucketEdges,
      mem_conflictEdges] at he
    rcases he with (⟨_, _, _, rfl, hne⟩ | ⟨_, _, rfl, rfl, hinv⟩) |
        ⟨_, _, p, q, hadj, rfl, rfl, _, hcol⟩
    · exact hne (h1'.symm.trans h2')
    · rw [← h1', hbucket ⟨u₁, hu₁⟩] at hinv
      exact Bool.false_ne_true (hinv.symm.trans (ha_valid ⟨u₁, hu₁⟩))
    · simp only [colorAt, ← h1', ← h2', hbucket] at hcol
      exact hf p q hadj (Fin.ext ((ha_col p).symm.trans (hcol.trans (ha_col q))))
  · rintro ⟨r, _, π₁, π₂, hG⟩
    change Equiv.Perm (Fin n) at π₁ π₂
    have hπ_eq (i : Fin n) : π₁ i = π₂ i := by
      by_contra hne
      refine hG _ _ _ _ ?_ i.isLt (π₁ i).isLt i.isLt (π₂ i).isLt rfl rfl
      simp only [bpisOfColoring, List.mem_append, mem_consistencyEdges]
      exact Or.inl (Or.inl ⟨i.isLt, (π₁ i).isLt, (π₂ i).isLt, trivial, mt Fin.ext hne⟩)
    have hvalid (i : Fin n) :
        validAssignment b (bucketOf (numAssignments N) n (wordLen N) r (π₁ i).val) = true := by
      by_contra hinv
      refine hG _ _ _ _ ?_ i.isLt (π₁ i).isLt i.isLt (π₁ i).isLt rfl (hπ_eq i).symm
      simp only [bpisOfColoring, List.mem_append, mem_invalidBucketEdges]
      exact Or.inl (Or.inr ⟨i.isLt, (π₁ i).isLt, trivial, trivial, Bool.eq_false_iff.2 hinv⟩)
    let c (p : Fin N) : ℕ :=
      colorAt N r (π₁ ⟨p.val / b, div_blockSize_lt_numBlocks p.isLt⟩).val (p.val % b)
    have hc_lt (p : Fin N) : c p < 3 := by
      have hv := hvalid ⟨p.val / b, div_blockSize_lt_numBlocks p.isLt⟩
      simp only [validAssignment, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hv
      exact hv (p.val % b) (Nat.mod_lt _ (Nat.succ_pos _))
    refine ⟨fun p => ⟨c p, hc_lt p⟩, fun p q hadj hfeq => ?_⟩
    set i₁ : Fin n := ⟨p.val / b, div_blockSize_lt_numBlocks p.isLt⟩
    set i₂ : Fin n := ⟨q.val / b, div_blockSize_lt_numBlocks q.isLt⟩
    refine hG _ _ _ _ ?_ i₁.isLt (π₁ i₁).isLt i₂.isLt (π₁ i₂).isLt rfl (hπ_eq i₂).symm
    simp only [bpisOfColoring, List.mem_append, mem_conflictEdges]
    refine Or.inr ⟨(π₁ i₁).isLt, (π₁ i₂).isLt, p, q, hadj, rfl, rfl, ?_, congrArg Fin.val hfeq⟩
    exact (em (i₁.val = i₂.val)).symm.imp id fun h => congrArg (fun k => (π₁ k).val) (Fin.ext h)

/-! ### Polynomial-time computability of the reduction -/

@[local fun_prop]
private theorem computableInPolyTime_numAssignments :
    ComputableInPolyTime numAssignments encUnary encUnary :=
  binary_to_unary_bounded (binary_two_pow.comp (by fun_prop [blockSize]))
    (by fun_prop : ComputableInPolyTime (fun n => 4 * n + 4) encUnary encUnary) numAssignments_le

/-- Computing `searchBits` is polynomial-time in the plain machine model. -/
@[fun_prop]
theorem computableInPolyTime_searchBits :
    ComputableInPolyTime searchBits encUnary encUnary := by
  fun_prop [searchBits, wordLen, numBlocks, blockSize]

@[local fun_prop]
private theorem computableInPolyTime_extractColor
    {γ : Type} {encIn : γ ↪ List Bool} {c u : γ → ℕ}
    (hc : ComputableInPolyTime c encIn encUnary)
    (_hu : ComputableInPolyTime u encIn encUnary) :
    ComputableInPolyTime (fun x => extractColor (c x) (u x)) encIn encUnary := by
  have _ : ComputableInPolyTime c encIn encNat := unary_to_binary.comp hc
  fun_prop [extractColor]

/-- Constructing `bpisOfColoring (H, r)` is polynomial-time in the plain machine model. -/
@[fun_prop]
theorem computableInPolyTime_bpisOfColoring :
    ComputableInPolyTime bpisOfColoring (encProd encGraph encNat)
      encBipartitePermutationGraph := by
  refine encBipartitePermutationGraph_mk_polyTime (by fun_prop [numBlocks, blockSize]) ?_
  fun_prop [consistencyEdges, invalidBucketEdges, validAssignment, conflictEdges,
    vertexConflictEdges, pairConflictEdges, innerConflictEdges, innerConflictBuckets,
    innerConflictTest, colorAt, bucketOf, thresholdOf, wordLen, numBlocks, blockSize]

/-- Converting a `BipartitePermutationGraph` from unary to binary coordinate encoding is
polynomial-time in the plain machine model. -/
@[fun_prop]
theorem computableInPolyTime_toBinary :
    ComputableInPolyTime id encBipartitePermutationGraph
      encBipartitePermutationGraphBinary := by
  have h : ComputableInPolyTime
      (fun p : ℕ × List ((ℕ × ℕ) × (ℕ × ℕ)) =>
        (p.1, p.2.map fun e => ((e.1.1, e.1.2), (e.2.1, e.2.2))))
      encBipartitePermutationGraphFields encBipartitePermutationGraphBinaryFields := by
    fun_prop
  exact (h.comp (of_eq (f := fun G : BipartitePermutationGraph => (G.n, G.edges))
      (encIn := encBipartitePermutationGraph) fun _ => rfl)).of_enc_eq fun ⟨_, _⟩ => by
    simp [encBipartitePermutationGraphBinary_apply]

/-- Constructing `bpisOfColoring (H, r)` under binary coordinate encoding is polynomial-time in the
plain machine model. -/
@[fun_prop]
theorem computableInPolyTime_bpisOfColoring_binary :
    ComputableInPolyTime bpisOfColoring (encProd encGraph encNat)
      encBipartitePermutationGraphBinary :=
  computableInPolyTime_toBinary.comp computableInPolyTime_bpisOfColoring

/-- Computing `searchBits H.vertices.length` from a graph `H` is polynomial-time in the plain
machine model. -/
@[fun_prop]
theorem computableInPolyTime_searchBits_length :
    ComputableInPolyTime (fun H : Graph => searchBits H.vertices.length) encGraph encUnary := by
  fun_prop

/-! ### Exhaustive search over threshold tables -/

/-- **Transfer of exponential-time deciders along the block-sorting reduction**: for every
$M \ge 1$ and $\delta \ge 0$, a decider for `BipartitePermutationIndependentSet` within time
$2^{\delta n \log_2 n} \cdot \mathrm{poly}(|G|)$ yields a decider for `ThreeColoring` within time
$2^{(1 / M + 10 \delta) |V|} \cdot \mathrm{poly}(|H|)$. -/
theorem decidableInExpTime_ThreeColoring_of_bpis {M : ℕ} (hM : 0 < M) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : DecidableInExpTime BipartitePermutationIndependentSet encBipartitePermutationGraph
      (fun G => G.n * Nat.log 2 G.n) δ) :
    DecidableInExpTime ThreeColoring encGraph (fun H => H.vertices.length) (1 / M + 10 * δ) := by
  simpa using h.of_exhaustiveSearch computableInPolyTime_bpisOfColoring
    computableInPolyTime_searchBits_length mem_ThreeColoring_iff_exists_bpisOfColoring (c := 10)
    (fun H r => by have := fst_bpisOfColoring_mul_log_le H r; omega)
    (fun H => searchBits_le_div_add H.vertices.length hM) hδ

private theorem not_decidableInPowerExpTime_of_SH (h : SH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) {enc : BipartitePermutationGraph ↪ List Bool}
    (hf : ComputableInPolyTime bpisOfColoring (encProd encGraph encNat) enc) :
    ¬DecidableInPowerExpTime BipartitePermutationIndependentSet enc (fun G => G.n) p := by
  intro hFast
  apply h.not_decidableInPowerExpTime_ThreeColoring_vertices
    (hp.trans_le (le_max_right (3 / 4 : ℝ) p)) (max_lt_iff.mpr ⟨by norm_num, hp1⟩)
  simpa only [one_mul] using hFast.of_exhaustiveSearch hf computableInPolyTime_searchBits_length
    mem_ThreeColoring_iff_exists_bpisOfColoring (C := 48) (K := 1) (q := 3 / 4) (b := 1)
    (fun H => searchBits_le_three_quarters H.vertices.length) (fun H _ => by
      rw [Real.rpow_one]
      have hN : numBlocks H.vertices.length + 1 ≤ (1 + 1) * (H.vertices.length + 1) := by
        have := numBlocks_le H.vertices.length
        omega
      exact_mod_cast hN) hp.le

end BipartitePermutationIndependentSet

/-- Under SH, the unary-encoded Bipartite Permutation Independent Set problem admits no fixed
power saving in the exponent measured in the size of one permutation block. The reduction from
3-coloring enumerates threshold tables with `O((|V| + 1) ^ (3/4))` bits. -/
theorem SH.not_decidableInPowerExpTime_BipartitePermutationIndependentSet (h : SH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬DecidableInPowerExpTime BipartitePermutationIndependentSet encBipartitePermutationGraph
      (fun G => G.n) p :=
  BipartitePermutationIndependentSet.not_decidableInPowerExpTime_of_SH h hp hp1
    BipartitePermutationIndependentSet.computableInPolyTime_bpisOfColoring

/-- Under SH, the same block-size lower bound holds with binary coordinates. -/
theorem SH.not_decidableInPowerExpTime_BipartitePermutationIndependentSet_binary (h : SH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬DecidableInPowerExpTime BipartitePermutationIndependentSet encBipartitePermutationGraphBinary
      (fun G => G.n) p :=
  BipartitePermutationIndependentSet.not_decidableInPowerExpTime_of_SH h hp hp1
    BipartitePermutationIndependentSet.computableInPolyTime_bpisOfColoring_binary

open BipartitePermutationIndependentSet in
/-- **Subexponential-time transfer from `BipartitePermutationIndependentSet` to `ThreeColoring`**,
along the block-sorting reduction behind [LokshtanovMarxSaurabh2018, Theorem 2.11]: if for every
$\delta > 0$ `BipartitePermutationIndependentSet` is decidable within time $2^{\delta n \log_2 n}$
times a polynomial, then for every $\delta > 0$ `ThreeColoring` is decidable within time
$2^{\delta |V|}$ times a polynomial; the machine and the polynomial may depend on $\delta$. This
transfers an upper bound and proves no lower bound; the source uses the reduction to prove a lower
bound under the exponential time hypothesis. -/
theorem DecidableInSubexpTime.threeColoring_of_bipartitePermutationIndependentSet
    (h : DecidableInSubexpTime BipartitePermutationIndependentSet encBipartitePermutationGraph
      fun G => G.n * Nat.log 2 G.n) :
    DecidableInSubexpTime ThreeColoring encGraph fun H => H.vertices.length :=
  h.of_exhaustiveSearch computableInPolyTime_bpisOfColoring computableInPolyTime_searchBits_length
    mem_ThreeColoring_iff_exists_bpisOfColoring (c := 10)
    (fun H r => by have := fst_bpisOfColoring_mul_log_le H r; omega)
    (fun M hM => ⟨48 * (48 * M) ^ 3, fun H => searchBits_le_div_add H.vertices.length hM⟩)

end
end Cslib.Complexity
