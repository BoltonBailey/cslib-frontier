/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.DisjointSet.InverseAckermannLowerBound.ColoredForest
public import CslibFrontier.DataStructure.DisjointSet.InverseAckermannLowerBound.ForestTrace
public import CslibFrontier.DataStructure.DisjointSet.InverseAckermannLowerBound.HardSchedule
public import CslibFrontier.DataStructure.DisjointSet.InverseAckermannLowerBound.AckermannSandwich
public import CslibFrontier.DataStructure.DisjointSet.InverseAckermannLowerBound.UnionFindCoupling
import CslibFrontier.DataStructure.DisjointSet.Tarjan

/-!
# `Ω(m · α(m, n))` for Memoryless Ancestor-Rewiring Disjoint-Set Forests

For every memoryless ancestor-rewiring policy (`AdversaryPolicy`: the linking rule and the
strict-ancestor rewiring of each find path depend only on the current forest) and all
`m ≥ n ≥ 1`, some sequence of `m` links and finds on `n` singletons visits at least
`m * α(m, n) / 8` nodes. Full path compression, path halving and path splitting
([TarjanVanLeeuwen1984]) are such policies. For the array-backed `UnionFind.run` (full compression,
union by rank) the bound matches the upper bound `UnionFind.tarjan_run_two_param` ([Tarjan1975];
[Seidel2006]; [CLRS2009]), so its worst-case cost is `Θ(m · α(m, n))`. Here `α` is
`Nat.inverseAckermannTwo`, a constant-shift variant of Tarjan's function.

The range `m ≥ n ≥ 1` matches [Tarjan1977], Theorem 5.4, but both the model and the meaning of
`m` differ. Tarjan's hard instance performs `m` finds intermixed with `n - 1` unions and counts
reference-machine instructions under the separated-record conditions (which allow auxiliary node
state and non-ancestor restructuring); that theorem is not proved here and remains open in this
library. Here the memoryless ancestor-rewiring policy (`AdversaryPolicy`) is fixed first,
`nl + q = m` counts total links and finds, and the lower bound charges `q + c` find-path node
visits.

1. **Colored pointer forests (`ColoredForest`):** full path compression, path halving and path
   splitting, with the pointwise coarsened-color star-lift lemma.
2. **Policies, traces and tournaments (`ForestTrace`):** `AdversaryPolicy`, `IsValidForestExec`,
   `IsValidRankedForestExec`, ghost-ranked `ForestTrace` combinators, equal-rank pairing
   tournaments, block/star lifting, recoloring, and multi-token patching.
3. **Primitive-recursive hard schedule (`HardSchedule`):** the schedule `hardRank k d` and
   `hardFindCount k d`, forcing `k * hardFindCount k d` color-changing pointer traversals on
   `2 ^ hardRank k d` nodes under every `AdversaryPolicy`, and its side-by-side run on disjoint
   blocks.
4. **All sizes:** the sizes `hardSize k q = 2 ^ hardRank k (4 ^ (k - 1) * q)` are extremely sparse
   (at `k = 2, q ≥ 1` each is at least `2 ^ 2 ^ 2059`). For given `m ≥ n`, let `q = m / n` and take
   the largest `k` with `2 * hardSize k q ≤ n`. Disjoint blocks of that size fill at least a quarter
   of the nodes, and the failure of level `k + 1` gives `α(m, n) ≤ k + 3` (`AckermannSandwich`), so
   the gaps between sizes cost only an additive constant in `α`.
5. **`UnionFind.run` coupling and pure-query potential (`UnionFindCoupling`):** compiles ranked
   executions into `UnionFind.run (UnionFind.init n)` clients and bounds pure `same` sequences via
   the `deepSet` cardinality potential.

## Main definitions

* `Cslib.DataStructure.DisjointSet.LowerBound.ColoredPointerForest`: separable colored
  parent-pointer forest on `Fin V` colored by `Fin K`.
* `Cslib.DataStructure.DisjointSet.LowerBound.rootChain`: fuel-bounded root-directed parent chain
  from a query node.
* `Cslib.DataStructure.DisjointSet.LowerBound.colorCrossings`: count of color-changing parent edges
  along a node chain.
* `Cslib.DataStructure.DisjointSet.LowerBound.IsValidPathRewire`: valid strict-ancestor rewiring
  relation along a find chain.
* `Cslib.DataStructure.DisjointSet.LowerBound.fullCompressParent`,
  `Cslib.DataStructure.DisjointSet.LowerBound.pathHalveChain`,
  `Cslib.DataStructure.DisjointSet.LowerBound.pathSplitParent`: computable parent maps for full
  compression, path halving, and path splitting.
* `Cslib.DataStructure.DisjointSet.LowerBound.hardRank`,
  `Cslib.DataStructure.DisjointSet.LowerBound.hardFindCount`,
  `Cslib.DataStructure.DisjointSet.LowerBound.hardSize`,
  `Cslib.DataStructure.DisjointSet.LowerBound.hardOpCount`: primitive-recursive schedule parameters.
* `Cslib.DataStructure.DisjointSet.LowerBound.AdversaryPolicy`,
  `Cslib.DataStructure.DisjointSet.LowerBound.IsValidForestExec`,
  `Cslib.DataStructure.DisjointSet.LowerBound.IsValidRankedForestExec`: adversarial tie-breaking /
  rewiring policies and operational forest executions (tracking link count, query count, color
  crossings, and equal-ghost-rank linking).
* `Cslib.DataStructure.DisjointSet.LowerBound.runSameList`: client executing a sequence of pure
  equivalence queries.

## Main results

* `Cslib.DataStructure.DisjointSet.LowerBound.exists_standardCompressions_valid`: full compression,
  path halving, and path splitting preserve acyclicity and satisfy `IsValidPathRewire`.
* `Cslib.DataStructure.DisjointSet.LowerBound.colorCrossings_coarse_add_one_le`: pointwise
  coarsened-coloring star-lift inequality.
* `Cslib.DataStructure.DisjointSet.LowerBound.exists_validForestExec_hardSchedule`:
  `k * hardFindCount k d` crossing lower bound at size `2 ^ hardRank k d` for every multi-token
  forest and `AdversaryPolicy`.
* `Cslib.DataStructure.DisjointSet.LowerBound.exists_rankedForestExec_omega_inverseAckermann`:
  `Ω(m · α(m, n))` lower bound for every `AdversaryPolicy` and all `m ≥ n ≥ 1`.
* `Cslib.DataStructure.DisjointSet.LowerBound.pathHalving_and_pathSplitting_omega_inverseAckermann`:
  the same bound for exact path halving and exact path splitting with any memoryless linking rule
  ([TarjanVanLeeuwen1984]).
* `Cslib.DataStructure.DisjointSet.LowerBound.inverseAckermannTwo_le_of_log_le`,
  `Cslib.DataStructure.DisjointSet.LowerBound.le_inverseAckermannTwo_hardParams`: upper and lower
  bounds on `α(m, n)` from the schedule level.
* `Cslib.DataStructure.DisjointSet.LowerBound.unionFind_twoParam_inverseAckermann_pincer`:
  worst-case `Θ(m · α(m, n))` cost of `UnionFind.run` at all `m ≥ n ≥ 1`.
* `Cslib.DataStructure.DisjointSet.LowerBound.not_exists_linear_bound_unionFind`: superlinearity of
  `UnionFind.run` at every density `q : ℕ`.
* `Cslib.DataStructure.DisjointSet.LowerBound.runSameList_total_le_linear`: linear
  `4 * qs.length + n` step bound for pure `same` sequences.

## Implementation notes

This umbrella module re-exports the five infrastructure submodules under
`CslibFrontier.DataStructure.DisjointSet.InverseAckermannLowerBound` and proves the headline
results in one defining module so downstream clients and result registries import a single entry
point. Reducible abbreviations `hardSize`, `hardOpCount`, and `ColoredPointerForest.discrete` keep
every public theorem statement free of inline `let` bindings while preserving definitional
compatibility.

## References

* [CLRS2009]
* [Seidel2006]
* [Tarjan1975]
* [Tarjan1977]
* [Tarjan1979]
* [TarjanVanLeeuwen1984]
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.DataStructure.DisjointSet.LowerBound

open Cslib.DataStructure Cslib.DataStructure.DisjointSet

/-! ### Standard compression validity and coarsened-coloring star-lift -/

/-- Full path compression, path halving, and path splitting each preserve acyclicity and satisfy
`IsValidPathRewire` with their exact computable parent arrays. -/
theorem exists_standardCompressions_valid {K V : ℕ} (F : ColoredPointerForest K V) (v : Fin V) :
    (∃ F' : ColoredPointerForest K V,
      F'.parent = fullCompressParent F v ∧ IsValidPathRewire F F' v) ∧
    (∃ F' : ColoredPointerForest K V,
      F'.parent = pathHalveChain F.parent (rootChain F V v) ∧ IsValidPathRewire F F' v) ∧
    (∃ F' : ColoredPointerForest K V,
      F'.parent = pathSplitParent F v ∧ IsValidPathRewire F F' v) :=
  ⟨⟨(fullCompressParent_valid F v).toForest, rfl,
      (fullCompressParent_valid F v).isValidPathRewire⟩,
   ⟨(pathHalveChain_valid F v).toForest, rfl,
      (pathHalveChain_valid F v).isValidPathRewire⟩,
   ⟨(pathSplitParent_valid F v).toForest, rfl,
      (pathSplitParent_valid F v).isValidPathRewire⟩⟩

/-- **Pointwise Coarsened-Coloring Star-Lift Lemma:** when every node of fine color `F.col v` has
its parent in the same coarse `blockSize`-block while the root of `v` has a distinct fine color,
fine color crossings exceed coarse block crossings by at least `1`. -/
theorem colorCrossings_coarse_add_one_le {numBlocks blockSize V : ℕ}
    (F : ColoredPointerForest (numBlocks * blockSize) V) (v : Fin V)
    (hlocal : ∀ u : Fin V, F.col u = F.col v →
      (F.col (F.parent u)).val / blockSize = (F.col v).val / blockSize)
    (hne_root : F.col (F.parent^[V] v) ≠ F.col v) :
    colorCrossings (coarseColor ∘ F.col) (rootChain F V v) + 1 ≤
      colorCrossings F.col (rootChain F V v) :=
  colorCrossings_coarse_chain_le F coarseColor v (fun u hu => Fin.ext (hlocal u hu)) hne_root

/-! ### Level-`(k, d)` lower bound for memoryless ancestor-rewiring policies -/

/-- **Level-`(k, d)` crossing lower bound for memoryless ancestor-rewiring policies**
(`AdversaryPolicy`; after the separable-machine arguments of [Tarjan1977] and [Tarjan1979]), at the
single size of `2 ^ hardRank k d` root tokens: for all `k ≥ 1` and `d : ℕ`, every valid multi-token
forest `F₀` with one root token per color, and every `AdversaryPolicy`, there exists a valid
execution performing `2 ^ hardRank k d - 1` equal-ghost-rank root links (so each merged root
combines `2 ^ r` root tokens at ghost rank `r`, independent of pre-existing physical component sizes
or heights in `F₀`) and issuing `hardFindCount k d` queries traversing at least
`k * hardFindCount k d` color-changing parent pointers. -/
theorem exists_validForestExec_hardSchedule {k : ℕ} (hk : 1 ≤ k) (d : ℕ) {V : ℕ}
    (pol : AdversaryPolicy (2 ^ hardRank k d) V)
    (F₀ : ColoredPointerForest (2 ^ hardRank k d) V)
    (tok : Fin (2 ^ hardRank k d) → Fin V)
    (htok : ∀ c : Fin (2 ^ hardRank k d), F₀.col (tok c) = c)
    (hroot : ∀ c : Fin (2 ^ hardRank k d), F₀.parent (tok c) = tok c) :
    ∃ (F₁ : ColoredPointerForest (2 ^ hardRank k d) V) (grk₁ : Fin V → ℕ) (crossSteps : ℕ),
      IsValidForestExec pol F₀ F₁ (2 ^ hardRank k d - 1) (hardFindCount k d) crossSteps ∧
      IsValidRankedForestExec pol F₀ (fun _ => 0) F₁ grk₁ (2 ^ hardRank k d - 1)
        (hardFindCount k d) crossSteps ∧
      k * hardFindCount k d ≤ crossSteps := by
  let G₀ : ColoredPointerForest (2 ^ hardRank k d) V := ⟨id, F₀.col, fun _ => rfl⟩
  have hinit : ScheduleInit (D := 2 * d) 0 G₀ (fun _ => 0) tok (fun c _ => tok c) :=
    ⟨htok, fun _ => rfl, fun _ => rfl, fun c _ => htok c,
      fun _ _ => Function.iterate_id V ▸ rfl, fun _ => rfl⟩
  obtain ⟨_, grk₁, ps, crossSteps, _, hsched⟩ :=
    hardSchedule_aux k hk d 0 (patchPolicy pol tok F₀) G₀ (fun _ => 0) tok (fun c _ => tok c) hinit
  have hcl₀ : ∀ u, (∃ c, u = tok c) → ∃ c, G₀.parent u = tok c := fun _ h => h
  have hpf₀ : patchForest tok F₀ G₀ hcl₀ = F₀ := by
    apply ColoredPointerForest.ext
    · funext u
      change patchParent tok F₀.parent G₀.parent u = F₀.parent u
      by_cases hu : ∃ c, u = tok c
      · obtain ⟨c, rfl⟩ := hu
        rw [patchParent, ite_eq_left ⟨c, rfl⟩]
        exact (hroot c).symm
      · exact ite_eq_right hu
    · rfl
  obtain ⟨F₁, hexec⟩ := hsched.trace.toExec_patch hcl₀ fun v hv => by
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hv
    exact ⟨p.1, rfl⟩
  rw [hpf₀, List.length_map, hsched.ps_length] at hexec
  exact ⟨F₁, grk₁, crossSteps, hexec.toExec, hexec, hsched.crossings_ge⟩

/-! ### Inverse-Ackermann bounds and the lower bound at all sizes -/

/-- If `n` has at most `hardRank k (4 ^ (k - 1) * (m / n))` binary digits after the leading one,
then `Nat.inverseAckermannTwo m n ≤ k + 2`. -/
theorem inverseAckermannTwo_le_of_log_le {k m n : ℕ}
    (hlog : Nat.log 2 n ≤ hardRank k (4 ^ (k - 1) * (m / n))) :
    Nat.inverseAckermannTwo m n ≤ k + 2 := by
  rcases k with _ | k
  · rw [hardRank_zero] at hlog
    rw [Nat.inverseAckermannTwo_eq_one_of_log_le (hlog.trans (Nat.zero_le _))]
    decide
  · rw [Nat.inverseAckermannTwo, Nat.inverseAckermannAt_le_iff (by omega),
      max_eq_right (Nat.succ_pos _)]
    simp only [Nat.add_sub_cancel] at hlog
    set q := m / n
    set d := 4 ^ k * q
    have hrk : hardRank (k + 1) d < Nat.ackermann (k + 2) (2 * d + 2) :=
      hardRank_lt_ackermann_upper (k + 1) d
    have hd_le : 2 * d + 3 ≤ Nat.ackermann (k + 2) (q + 1) :=
      two_mul_four_pow_lt_ackermann q k
    have hq_le : q + 1 < Nat.ackermann (k + 2) (2 * d + 2) := by
      have hqd : q ≤ d := Nat.le_mul_of_pos_left q (Nat.pow_pos (by decide))
      exact lt_of_le_of_lt (by omega) (Nat.lt_ackermann (k + 2) (2 * d + 2))
    have hdouble :
        2 * Nat.ackermann (k + 2) (2 * d + 2) + 2 < Nat.ackermann (k + 2) (2 * d + 3) :=
      two_mul_ackermann_lt_succ (k := k + 2) (by omega) (2 * d + 2)
    have hstep : Nat.ackermann (k + 2) (2 * d + 3) ≤ Nat.ackermann (k + 1 + 2) (q + 1) :=
      ackermann_apply_le_succ hd_le
    omega

/-- Lower bound `k + 1 ≤ Nat.inverseAckermannTwo m N` for all `k ≥ 2, q ≥ 1`. -/
theorem le_inverseAckermannTwo_hardParams {k q : ℕ} (hk : 2 ≤ k) (hq : 1 ≤ q) :
    k + 1 ≤ Nat.inverseAckermannTwo (hardOpCount k q) (hardSize k q) := by
  refine Nat.succ_le_of_lt (Nat.lt_of_not_ge fun hle => ?_)
  have hlt := (Nat.inverseAckermannAt_le_iff (k := k) (by omega)).mp hle
  rw [hardParams_div k q, max_eq_right (Nat.succ_pos q),
    Nat.log_pow (b := 2) (by decide)] at hlt
  have hge : Nat.ackermann k (q + 1) ≤ hardRank k (4 ^ (k - 1) * q) := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
    cases k' with
    | zero =>
      exact (ackermann_two_le_hardRank (q + 1)).trans (hardRank_mono_right 2 (by omega))
    | succ k₀ =>
      have hp : 16 ≤ 4 ^ (k₀ + 2) := by
        calc (16 : ℕ) = 4 ^ 2 := rfl
          _ ≤ 4 ^ (k₀ + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      have hmul : 16 * q ≤ 4 ^ (k₀ + 2) * q := Nat.mul_le_mul_right q hp
      exact (ackermann_le_hardRank_ge_three k₀ (q + 1)).trans
        (hardRank_mono_right (k₀ + 3) (by
          simp only [Nat.succ_sub_one]
          omega))
  omega

/-- For `1 ≤ n` and `m / n ≥ 1`, either `n` is too small for level `1` and `α(m, n) ≤ 3`, or some
level `k ≥ 1` has `2 * hardSize k (m / n) ≤ n` and `α(m, n) ≤ k + 3`. -/
private theorem exists_level {m n : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ m / n) :
    Nat.inverseAckermannTwo m n ≤ 3 ∨
      ∃ k, 1 ≤ k ∧ 2 * hardSize k (m / n) ≤ n ∧ Nat.inverseAckermannTwo m n ≤ k + 3 := by
  have halpha : ∀ j, n < 2 * hardSize (j + 1) (m / n) → Nat.inverseAckermannTwo m n ≤ j + 3 :=
    fun j hj => inverseAckermannTwo_le_of_log_le
      (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) (hj.trans_eq Nat.pow_succ'.symm)))
  have hex : ∃ j, n < 2 * hardSize (j + 1) (m / n) := by
    refine ⟨n, ?_⟩
    have hd : 1 ≤ 4 ^ (n + 1 - 1) * (m / n) := Nat.mul_pos (Nat.pow_pos (by decide)) hq
    have h1 := two_mul_le_hardRank (k := n + 1) hd
    have h2 : hardRank (n + 1) (4 ^ (n + 1 - 1) * (m / n)) < hardSize (n + 1) (m / n) :=
      Nat.lt_two_pow_self
    omega
  have hmin := fun j => Nat.find_min (m := j) hex
  have hj := halpha _ (Nat.find_spec hex)
  rcases hfind : Nat.find hex with _ | j
  · exact Or.inl (by rwa [hfind] at hj)
  · rw [hfind] at hj
    exact Or.inr ⟨j + 1, Nat.succ_pos j, Nat.le_of_not_lt (hmin j (by omega)), hj⟩

/-- Queries on the discrete forest traverse no edges and change nothing, so any number `p` of them
can precede an execution. -/
private theorem prepend_trivial_finds {n nl q c : ℕ} {pol : AdversaryPolicy n n} (v : Fin n)
    {grk₀ grk₁ : Fin n → ℕ} {F₁ : ColoredPointerForest n n}
    (h : IsValidRankedForestExec pol (ColoredPointerForest.discrete n) grk₀ F₁ grk₁ nl q c) :
    ∀ p : ℕ, IsValidRankedForestExec pol (ColoredPointerForest.discrete n) grk₀ F₁ grk₁ nl
      (q + p) c
  | 0 => h
  | p + 1 => by
    let F := ColoredPointerForest.discrete n
    have hch : rootChain F n v = [v] := rootChain_eq_of_parent_eq _ rfl
    have hrw := pol.valid_rewire F v
    have hfix : pol.rewire F v = F := by
      refine ColoredPointerForest.ext (funext fun u => ?_) hrw.col_eq
      by_cases hu : u = v
      · subst hu
        simpa only [F, Function.iterate_id, id_eq] using hrw.parent_root
      · exact hrw.parent_eq_of_notMem u (by rwa [hch, List.mem_singleton])
    have hrest : IsValidRankedForestExec pol (pol.rewire F v) grk₀ F₁ grk₁ nl (q + p) c := by
      rw [hfix]
      exact prepend_trivial_finds v h p
    have hfind := IsValidRankedForestExec.find v hrest
    rw [hch] at hfind
    simpa only [colorCrossings, Nat.zero_add, Nat.add_assoc] using hfind

/-- **`Ω(m · α(m, n))` for every memoryless ancestor-rewiring policy, at all `m ≥ n ≥ 1`.** For
every `AdversaryPolicy` (a linking rule and a strict-ancestor find-path rewiring, both functions of
the current forest only), some execution on `n` singletons has exactly `m` operations, `nl` links
and `q` finds, whose finds visit `q + c` nodes in total with
`m * Nat.inverseAckermannTwo m n ≤ 8 * (q + c)`. Every node has its own color, so `c` counts all
parent pointers traversed.

This is an analogue of [Tarjan1977], Theorem 5.4, for a narrower model, not that theorem:
Tarjan's hard instance has `m` finds and `n - 1` intermixed unions and counts reference-machine
instructions under the separated-record conditions (allowing auxiliary node state and non-ancestor
restructuring), whereas here `nl + q = m` counts total links and finds and `q + c` counts find-path
node visits. -/
theorem exists_rankedForestExec_omega_inverseAckermann {m n : ℕ} (hn : 1 ≤ n) (hm : n ≤ m)
    (pol : AdversaryPolicy n n) :
    ∃ (F₁ : ColoredPointerForest n n) (grk₁ : Fin n → ℕ) (nl q c : ℕ),
      IsValidRankedForestExec pol (ColoredPointerForest.discrete n) (fun _ => 0) F₁ grk₁ nl q c ∧
      nl + q = m ∧ m * Nat.inverseAckermannTwo m n ≤ 8 * (q + c) := by
  have hq : 1 ≤ m / n := Nat.div_pos hm hn
  rcases exists_level hn hq with halpha | ⟨k, hk, hkn, halpha⟩
  · -- Small `n`: `α(m, n) ≤ 3`, and `m` trivial queries suffice.
    refine ⟨_, _, 0, 0 + m, 0, prepend_trivial_finds ⟨0, hn⟩ (.refl _ _) m, by omega, ?_⟩
    have := Nat.mul_le_mul_left m halpha
    omega
  · -- Fill between `n / 4` and `n / 2` of the nodes with hard blocks of level `k`, then pad.
    set S := hardSize k (m / n)
    have hS : 0 < S := Nat.pow_pos (by decide)
    set K := n / (2 * S)
    have hK : 1 ≤ K := Nat.div_pos hkn (by omega)
    have hKS_le : 2 * (K * S) ≤ n := by
      have h := Nat.div_mul_le_self n (2 * S)
      rwa [Nat.mul_left_comm] at h
    have hKS_ge : n ≤ 4 * (K * S) := by
      have h : n < K * (2 * S) + 2 * S := Nat.lt_div_mul_add (by omega)
      rw [Nat.mul_left_comm] at h
      have : S ≤ K * S := Nat.le_mul_of_pos_left S hK
      omega
    obtain ⟨F₁, grk₁, qs, c, htr, hlen, hc⟩ :=
      hardSchedule_blocks (d := 4 ^ (k - 1) * (m / n)) (K := K) hk
        (show K * S ≤ n by omega) pol
    rw [hardFindCount_hardParams, Nat.mul_left_comm] at hlen
    -- `m < (m / n + 1) * n ≤ 2 * (m / n) * n ≤ 8 * qs.length`, and links plus queries fit in `m`.
    have hmn : m / n * n ≤ m := Nat.div_mul_le_self m n
    have hm_lt : m < m / n * n + n := Nat.lt_div_mul_add hn
    have hn_le : n ≤ m / n * n := Nat.le_mul_of_pos_left n hq
    have hQ_ge : m / n * n ≤ 4 * qs.length := by
      rw [hlen, Nat.mul_left_comm]
      exact Nat.mul_le_mul_left _ hKS_ge
    have hQ_le : 2 * qs.length ≤ m / n * n := by
      rw [hlen, Nat.mul_left_comm]
      exact Nat.mul_le_mul_left _ hKS_le
    have hnl : K * (S - 1) ≤ K * S := Nat.mul_le_mul_left K (Nat.sub_le S 1)
    refine ⟨F₁, grk₁, K * (S - 1), qs.length + (m - K * (S - 1) - qs.length), c,
      prepend_trivial_finds ⟨0, hn⟩ htr.toExec _, by omega, ?_⟩
    have hk8 : k * m ≤ 8 * c := by
      calc k * m ≤ k * (8 * qs.length) := Nat.mul_le_mul_left k (by omega)
        _ = 8 * (k * qs.length) := Nat.mul_left_comm k 8 _
        _ ≤ 8 * c := Nat.mul_le_mul_left 8 hc
    calc m * Nat.inverseAckermannTwo m n ≤ m * (k + 3) := Nat.mul_le_mul_left m halpha
      _ = k * m + 3 * m := by rw [Nat.mul_add, Nat.mul_comm m k, Nat.mul_comm m 3]
      _ ≤ 8 * (qs.length + (m - K * (S - 1) - qs.length) + c) := by omega

/-- **`Ω(m · α(m, n))` for path halving and path splitting under any memoryless linking rule, at
all `m ≥ n ≥ 1`** (algorithms of [TarjanVanLeeuwen1984]). For every `firstWins`, which picks the
surviving root from the current parent pointers, both exact path halving and exact path splitting
have an execution on `n` singletons with `m` operations whose `q` finds visit `q + c` nodes with
`m * Nat.inverseAckermannTwo m n ≤ 8 * (q + c)`. -/
theorem pathHalving_and_pathSplitting_omega_inverseAckermann {m n : ℕ} (hn : 1 ≤ n) (hm : n ≤ m)
    (firstWins : (Fin n → Fin n) → Fin n → Fin n → Bool) :
    (∃ (polHalve : AdversaryPolicy n n) (F₁ : ColoredPointerForest n n) (grk₁ : Fin n → ℕ)
        (nl q c : ℕ),
      polHalve.firstWins = firstWins ∧
      (∀ F v, (polHalve.rewire F v).parent = pathHalveChain F.parent (rootChain F n v)) ∧
      IsValidRankedForestExec polHalve (ColoredPointerForest.discrete n) (fun _ => 0) F₁ grk₁
        nl q c ∧
      nl + q = m ∧ m * Nat.inverseAckermannTwo m n ≤ 8 * (q + c)) ∧
    (∃ (polSplit : AdversaryPolicy n n) (F₁ : ColoredPointerForest n n) (grk₁ : Fin n → ℕ)
        (nl q c : ℕ),
      polSplit.firstWins = firstWins ∧
      (∀ F v, (polSplit.rewire F v).parent = pathSplitParent F v) ∧
      IsValidRankedForestExec polSplit (ColoredPointerForest.discrete n) (fun _ => 0) F₁ grk₁
        nl q c ∧
      nl + q = m ∧ m * Nat.inverseAckermannTwo m n ≤ 8 * (q + c)) := by
  let polHalve : AdversaryPolicy n n :=
    ⟨firstWins, fun F v => (pathHalveChain_valid F v).toForest,
      fun F v => (pathHalveChain_valid F v).isValidPathRewire⟩
  let polSplit : AdversaryPolicy n n :=
    ⟨firstWins, fun F v => (pathSplitParent_valid F v).toForest,
      fun F v => (pathSplitParent_valid F v).isValidPathRewire⟩
  obtain ⟨F₁, grk₁, nl, q, c, h⟩ := exists_rankedForestExec_omega_inverseAckermann hn hm polHalve
  obtain ⟨F₁', grk₁', nl', q', c', h'⟩ :=
    exists_rankedForestExec_omega_inverseAckermann hn hm polSplit
  exact ⟨⟨polHalve, F₁, grk₁, nl, q, c, rfl, fun _ _ => rfl, h⟩,
    ⟨polSplit, F₁', grk₁', nl', q', c', rfl, fun _ _ => rfl, h'⟩⟩

/-! ### Two-parameter `UnionFind.run` pincer, superlinearity, and pure-query contrast -/

/-- **Two-parameter `Θ(m · α(m, n))` worst case of `UnionFind.run` (full path compression, union by
rank) at all `m ≥ n ≥ 1`:** some client on `n` elements of total history length `m` (links and
finds combined, rather than `m` finds plus `n - 1` unions) forces
`m * Nat.inverseAckermannTwo m n ≤ 8 * steps`, while
`steps ≤ m * (5 * Nat.inverseAckermannTwo m n + 2)`. The universal upper bound for every client of
history length `m` is supplied separately by `UnionFind.tarjan_run_two_param` ([Tarjan1975]). -/
theorem unionFind_twoParam_inverseAckermann_pincer {m n : ℕ} (hn : 1 ≤ n) (hm : n ≤ m) :
    ∃ client : (spec n).Client PUnit,
      ((spec n).clientHistory (Partition.discrete n) client).length = m ∧
      m * Nat.inverseAckermannTwo m n ≤
        8 * total id (UnionFind.run (UnionFind.init n) client).traces ∧
      total id (UnionFind.run (UnionFind.init n) client).traces ≤
        m * (5 * Nat.inverseAckermannTwo m n + 2) := by
  obtain ⟨_, _, nl, q, c, hexec, hnq, hlb⟩ :=
    exists_rankedForestExec_omega_inverseAckermann hn hm (ufPolicy n)
  obtain ⟨client, hlen, hcost⟩ :=
    exec_to_unionFind_client hexec (UnionFind.init n) (Partition.discrete n)
      (fun u => UnionFind.parent_ofSize n u.val) (fun u => UnionFind.rank_ofSize n u.val)
  rw [hnq] at hlen
  obtain ⟨_, _, hub⟩ := UnionFind.tarjan_run_two_param client
  refine ⟨client, hlen, by omega, ?_⟩
  change total id (UnionFind.run (UnionFind.init n) client).traces ≤
    ((spec n).clientHistory (Partition.discrete n) client).length *
      (5 * Nat.inverseAckermannTwo
        ((spec n).clientHistory (Partition.discrete n) client).length n + 2) at hub
  rwa [hlen] at hub

/-- **Tarjan Superlinearity Theorem:** at every fixed density `q : ℕ`, no linear bound `C * m`
holds on the step cost of `UnionFind.run (UnionFind.init n)` across clients with `q * n ≤ m`. -/
theorem not_exists_linear_bound_unionFind (q : ℕ) :
    ¬ ∃ C : ℕ, ∀ (n : ℕ) (client : (spec n).Client PUnit),
      q * n ≤ ((spec n).clientHistory (Partition.discrete n) client).length →
      total id (UnionFind.run (UnionFind.init n) client).traces ≤
        C * ((spec n).clientHistory (Partition.discrete n) client).length := by
  rintro ⟨C, hC⟩
  -- At level `k = 8 * C + 2` and density `max 1 q`, `α(m, N) > 8 * C` contradicts the bound.
  set q' := max 1 q
  have hq' : 1 ≤ q' := Nat.le_max_left 1 q
  set N := hardSize (8 * C + 2) q'
  set m := hardOpCount (8 * C + 2) q'
  have hN : 1 ≤ N := Nat.one_le_pow _ 2 (by decide)
  have hqm : q' * N ≤ m := Nat.le_add_left _ _
  have hNm : N ≤ m := (Nat.le_mul_of_pos_left N hq').trans hqm
  obtain ⟨client, hlen, hlb, _⟩ := unionFind_twoParam_inverseAckermann_pincer hN hNm
  have hub := hC N client
    (hlen.symm ▸ (Nat.mul_le_mul_right N (Nat.le_max_right 1 q)).trans hqm)
  rw [hlen] at hub
  have halpha : 8 * C + 3 ≤ Nat.inverseAckermannTwo m N :=
    le_inverseAckermannTwo_hardParams (by omega) hq'
  have h : m * (8 * C + 3) ≤ m * (8 * C) := by
    calc m * (8 * C + 3) ≤ m * Nat.inverseAckermannTwo m N := Nat.mul_le_mul_left m halpha
      _ ≤ 8 * (C * m) := hlb.trans (Nat.mul_le_mul_left 8 hub)
      _ = m * (8 * C) := by rw [← Nat.mul_assoc, Nat.mul_comm]
  have := Nat.le_of_mul_le_mul_left h (hN.trans hNm)
  omega

/-- **Pure-Query Linear Cost Bound** ([CLRS2009]): from any `UnionFind.State n`, any sequence `qs`
of `same` queries finishes in at most `4 * qs.length + n` steps, showing that union–find
interleaving is necessary for superlinear cost. -/
theorem runSameList_total_le_linear {n : ℕ} (s : UnionFind.State n)
    (qs : List (Fin n × Fin n)) :
    total id (UnionFind.run s (runSameList qs)).traces ≤ 4 * qs.length + n := by
  have hpot := runSameList_total_add_deepSet_le qs s
  have hdeep : (deepSet s.uf).card ≤ n := (deepSet_card_le s.uf).trans (Nat.le_of_eq s.size_eq)
  omega

end Cslib.DataStructure.DisjointSet.LowerBound
