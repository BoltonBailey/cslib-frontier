/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Query.Sort.LEQuery.KeyOracle
public import CslibFrontier.Foundations.Combinatorics.Multigraph.MinimumSpanningForest
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Algorithms.Lean.Query.MinimumSpanningForest.Boruvka
import CslibFrontier.Algorithms.Lean.Query.MinimumSpanningForest.PathMaxima
import CslibFrontier.Algorithms.Lean.Query.MinimumSpanningForest.Certificate.Accounting
import CslibFrontier.Foundations.Data.List.SumBounds
import CslibFrontier.Tactic.LinarithCast

/-!
# Minimum spanning forests with a linear number of comparisons (Theorem 4.1)

Theorem 4.1 of [Khanna, Putterman and Song][KhannaPuttermanSong2026] (§4, p. 25): the
deterministic comparison (decision-tree) complexity of minimum spanning forests is `O(m)`.
`Cslib.Query.exists_msf_program_countQueries_le` states it: one absolute constant `C` such that
every finite multigraph with `m` edges has a comparison program that computes its minimum spanning
forest with at most `C m` comparisons, for every assignment of distinct weights. Its docstring maps
the statement to the paper's definition of `T*` (p. 5). The running time of Theorem 1.1 and
Corollary 4.2, which combines this bound with the separately formalized Pettie–Ramachandran
Word-RAM algorithm, is not proved here (#8624).

## Algorithm 2 (p. 25)

`Cslib.Query.linearMsf k ends S` is the paper's Algorithm 2 as a comparison program in
`FreeM (LEQuery E)`:

1. run `k` Borůvka steps (`Cslib.Query.boruvka`, Definition 2.8), which select the edges `chosen`,
   contract them and drop the self-loops, leaving the edges `rest` of the contracted multigraph;
2. if `rest` is empty, return `chosen`;
3. run the certificate procedure (`Cslib.Query.Certificate.certificate`, Algorithm 1, with the
   derandomized schedule and estimator and `γ = 32`) on `rest`, with the non-isolated vertices of
   the contracted multigraph, obtaining a forest `F`;
4. compute the edges `U(F)` of `rest` that `F` does not support, by path maxima on `F`
   (`Cslib.Query.pathMaxima`, Lemma 2.9), with one more comparison per edge;
5. return `chosen ∪ MSF(F ∪ U(F))`.

**Tying the knot.** The certificate procedure and line 5 make exact minimum spanning forest calls.
`linearMsf` answers each by a recursive call when its input has fewer edges than `S`, and
otherwise by Borůvka's algorithm run to completion, which is always correct. The definition is by
well-founded recursion on `|S|`. So every exact call is correct for distinct weights, by strong
induction, and `Cslib.Query.eval_linearMsf` holds for every `k`.

**The constants.** `γ = 32` makes the `8 m / γ` term of Lemma 3.1
(`Cslib.Query.Certificate.certificate_derandomized_accounting`) equal to `m / 4`. The number of
Borůvka steps `k = Cslib.Query.linearMsfSteps` satisfies `32 C² ≤ 2 ^ k` for the constant `C` of
Lemma 3.1, so that the `C √(m' n')` term is at most `m / 4`: the contracted multigraph has
`n' ≤ 2 m / 2 ^ k` non-isolated vertices and `m' ≤ m` edges. Then `|F| + |U(F)| + ∑ |E_i| ≤ m / 2`,
every exact call has fewer than `m` edges (when `rest` is nonempty, `m ≥ 1`), and the fallback
never runs. Strong induction gives `T(m) ≤ c m + 2 c (m / 2) = 2 c m`, where
`c = 2 k + |C'| + 22` collects the Borůvka steps (`2 k m`), the certificate procedure outside its
exact calls (`C' m`) and the unsupported edges (`16 |F| + 6 m'`)
(`Cslib.Query.countQueries_linearMsf_le`).

## Comparison with §4

* The paper removes isolated vertices from the contracted multigraph (line 3). Here the
  certificate procedure runs on the non-isolated vertices `X` of `rest` in the contracted
  multigraph, `|X| ≤ 2 |rest|` (`Cslib.Multigraph.card_support_le`), and the Borůvka halving
  (`Cslib.Query.card_support_boruvka_le`) bounds `|X|` by the non-isolated vertices of `S`
  divided by `2 ^ k`, so `n' ≤ 2 m / 2 ^ k` with no assumption on isolated vertices of the input.
* Self-loops, of the input and those created by contraction, are dropped by the Borůvka steps,
  which is what the paper's "contracted graph" means.
* The paper chooses `k` with `C_{1/8} 2^{(1-k)/2} ≤ 3/8` and `ε = 1/8`; here the `m`-term of
  Lemma 3.1 (`Cslib.Query.Certificate.certificate_derandomized_accounting`) is `8 m / γ` rather
  than `16 m / γ`, and `k` is chosen with `C √(2 / 2 ^ k) ≤ 1/4`. The recurrence
  `T(m) ≤ ∑ T(m_i) + O(m)` with `∑ m_i ≤ m / 2` is the paper's.

No step of §4 needed repair.

## Main definitions

* `Cslib.Query.linearMsf`: Algorithm 2 with `k` Borůvka steps.
* `Cslib.Query.linearMsfSteps`: the number of Borůvka steps of Theorem 4.1.

## Main results

* `Cslib.Query.exists_msf_program_countQueries_le`: **Theorem 4.1**.
* `Cslib.Query.eval_linearMsf`, `Cslib.Query.countQueries_linearMsf_le`: correctness and the
  comparison count of Algorithm 2.

## References

* [S. Khanna, A. Putterman and J. Song, *A Deterministic Linear Time Algorithm for Minimum
  Spanning Tree*][KhannaPuttermanSong2026], §1.1, p. 5 (the definition of `T*`), §2, pp. 11–12,
  and §4, pp. 25–26.
* [O. Borůvka, *O jistém problému minimálním*][Boruvka1926].
-/

public section

namespace Cslib.Query

open Finset Multigraph

variable {V E : Type} [DecidableEq V] [DecidableEq E]

/-! ### Borůvka's algorithm run to completion -/

/-- Borůvka's algorithm ([Boruvka1926]) run to completion, as a comparison program. After `|S| + 1`
Borůvka steps no edge remains, so the selected edges are the minimum spanning forest
(`eval_boruvkaMsf`). `Cslib.Query.linearMsf` falls back on it for an exact call on at least as many
edges as its own input, which never happens for distinct weights; it makes its decisions by
comparisons only, so the fallback is an honest exact subroutine. -/
private noncomputable def boruvkaMsf (ends : E → Sym2 V) (S : Finset E) :
    FreeM (LEQuery E) (Finset E) :=
  BoruvkaResult.chosen <$> boruvka ends S (#S + 1)

/-- Borůvka's algorithm computes the minimum spanning forest for distinct weights (§2, p. 12).
`|S| + 1` steps leave at most `2 |S| / 2 ^ (|S| + 1) < 1` non-isolated vertices, so no edge
remains. -/
private theorem eval_boruvkaMsf {W : Type} [LinearOrder W] (ends : E → Sym2 V) (S : Finset E)
    {w : E → W} (hw : Function.Injective w) :
    (boruvkaMsf ends S).eval (LEQuery.keyOracle w) = msf ends w S := by
  set r := (boruvka ends S (#S + 1)).eval (LEQuery.keyOracle w) with hr
  have hrest : r.rest = ∅ := by
    have h := card_support_boruvka_le ends S (#S + 1) (LEQuery.keyOracle w) hr.symm
    have hlt : #(support ends S) < 2 ^ (#S + 1) :=
      (card_support_le ends S).trans_lt (by
        rw [pow_succ, mul_two]
        have := Nat.lt_two_pow_self (n := #S)
        omega)
    rw [Nat.div_eq_of_lt hlt, Nat.le_zero, card_eq_zero] at h
    refine eq_empty_of_forall_notMem fun e he => ?_
    induction hvb : Sym2.map r.proj (ends e) using Sym2.ind with | _ v b =>
    exact notMem_empty v <| h ▸ mem_support.2 ⟨e, he,
      (isContraction_boruvka ends S (#S + 1) (LEQuery.keyOracle w)).not_isDiag e he, by simp [hvb]⟩
  rw [msf_eq_union_boruvka ends S (#S + 1) w hw hr.symm, hrest, subset_empty.1 (msf_subset w)]
  simp [boruvkaMsf, ← hr]

/-! ### The unsupported edges by path maxima -/

/-- Whether the edge `e` is unsupported, from the answer `pm` of path maxima on the forest: with
no heaviest edge on the path between its ends, `e` is unsupported exactly when its ends differ;
with a heaviest edge `f`, exactly when `f` is heavier than `e`, which takes one comparison. -/
private noncomputable def unsupportedTest (ends : E → Sym2 V) (pm : V → V → Option E) (e : E) :
    FreeM (LEQuery E) Bool :=
  match pm (Quot.out (ends e)).1 (Quot.out (ends e)).2 with
  | none => pure (decide ((Quot.out (ends e)).1 ≠ (Quot.out (ends e)).2))
  | some f => do return !(← LEQuery.ask f e)

/-- The edges of `S` unsupported by a forest `F` (§4, Algorithm 2, line 7, p. 25). Answer the path
maximum query of every edge of `S` on `F` (`Cslib.Query.pathMaxima`, the paper's Lemma 2.9), then
compare each edge with its path maximum: `e` is supported exactly when the heaviest edge on the
path of `F` between its ends is no heavier than `e`. -/
private noncomputable def unsupportedEdges (ends : E → Sym2 V) (F S : Finset E) :
    FreeM (LEQuery E) (Finset E) := do
  let pm ← pathMaxima ends F (S.toList.map fun e => Quot.out (ends e))
  let t ← FreeM.tabulateList (unsupportedTest ends pm) S.toList
  return {e ∈ S | t e = some true}

section Unsupported

variable {W : Type} [LinearOrder W] {w : E → W}

/-- For distinct weights and an acyclic `F`, `unsupportedEdges` computes the edges of `S` that `F`
does not support (§4, p. 25). -/
private theorem eval_unsupportedEdges (hw : Function.Injective w) {ends : E → Sym2 V} {F : Finset E}
    (hF : IsAcyclic ends (F : Set E)) (S : Finset E) :
    (unsupportedEdges ends F S).eval (LEQuery.keyOracle w) = unsupported ends w F S := by
  classical
  ext e
  simp only [unsupportedEdges, FreeM.eval_bind, FreeM.eval_pure, FreeM.eval_tabulateList,
    mem_filter, mem_toList, mem_unsupported]
  refine and_congr_right fun he => ?_
  set u := (Quot.out (ends e)).1
  set v := (Quot.out (ends e)).2
  have huv : ends e = s(u, v) := (Sym2.mk_fst_out_snd_out _).symm
  have hq : (u, v) ∈ S.toList.map fun e => Quot.out (ends e) :=
    List.mem_map.2 ⟨e, mem_toList.2 he, rfl⟩
  have horacle : ∀ a b, LEQuery.keyOracle w (.le a b) = decide (w a ≤ w b) := fun _ _ => rfl
  rw [supported_iff w huv]
  simp only [he, ↓reduceIte, Option.some.injEq, unsupportedTest]
  split
  · next h =>
    rw [pathMaxima_eq_none_iff hw horacle hF hq] at h
    simp only [FreeM.eval_pure, decide_eq_true_eq]
    refine ⟨fun hne hj => (h.resolve_left hne) (hj.mono fun _ => And.left),
      fun hn (heq : u = v) => hn (heq ▸ Joins.refl _)⟩
  · next f h =>
    obtain ⟨-, hle, hlt⟩ := (pathMaxima_eq_some_iff hw horacle hF hq f).1 h
    simp only [FreeM.eval_bind, LEQuery.eval_ask, LEQuery.keyOracle_le, FreeM.eval_pure,
      Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, not_le]
    refine ⟨fun hef hj => hlt (hj.mono fun _ => And.imp_right (·.trans_lt hef)),
      fun hn => by_contra fun hfe =>
        hn (hle.mono fun _ => And.imp_right (·.trans (not_lt.1 hfe)))⟩

/-- Against an oracle of weights, `unsupportedEdges` on an acyclic `F` makes at most
`16 |F| + 6 |S|` comparisons, `16 |F| + 5 |S|` for the path maxima and one more per edge
(§4, p. 25). -/
private theorem countQueries_unsupportedEdges_le {ends : E → Sym2 V} {F : Finset E}
    (hF : IsAcyclic ends (F : Set E)) (S : Finset E) :
    (unsupportedEdges ends F S).countQueries (LEQuery.keyOracle w) ≤ 16 * #F + 6 * #S := by
  have h₁ := countQueries_pathMaxima_le (LEQuery.keyOracle_le w) hF
    (S.toList.map fun e => Quot.out (ends e))
  have h₂ : ∀ pm : V → V → Option E,
      (FreeM.tabulateList (unsupportedTest ends pm) S.toList).countQueries
        (LEQuery.keyOracle w) ≤ #S := fun pm => by
    rw [FreeM.countQueries_eq_cost_one, FreeM.cost_tabulateList, ← length_toList]
    refine (List.sum_map_le_length_mul (c := 1) fun e _ => ?_).trans (by simp)
    rw [← FreeM.countQueries_eq_cost_one, unsupportedTest]
    split <;> simp
  simp only [List.length_map, length_toList, unsupportedEdges, FreeM.countQueries_bind,
    FreeM.countQueries_pure, add_zero] at h₁ ⊢
  have := h₂ ((pathMaxima ends F (S.toList.map fun e => Quot.out (ends e))).eval
    (LEQuery.keyOracle w))
  omega

end Unsupported

/-! ### Algorithm 2 -/

open Certificate

/-- A step in the proof of Theorem 4.1 of [KhannaPuttermanSong2026] (#8325): **Algorithm 2**
(§4, p. 25), with `k` Borůvka steps and the certificate procedure's parameter `γ = 32`. Run `k`
Borůvka steps, which select the edges `chosen`, contract them and drop self-loops; if no edge
remains, return `chosen`. Otherwise run the certificate procedure on the remaining edges `rest` of
the contracted multigraph, with its non-isolated vertices, obtaining a forest `F`; compute the
edges `U(F)` of `rest` that `F` does not support; and return `chosen` together with the minimum
spanning forest of `F ∪ U(F)`.

Every exact minimum spanning forest call, those of the certificate procedure and the final one,
is a recursive call when its input has fewer edges than `S`, and is otherwise Borůvka's algorithm
run to completion. The guard ties the knot by well-founded recursion on
the number of edges; for distinct weights and the constant `k = Cslib.Query.linearMsfSteps` it
never fails, since every exact call then has at most `|S| / 2` edges. Correctness holds for every
`k` (`Cslib.Query.eval_linearMsf`). -/
noncomputable def linearMsf (k : ℕ) (ends : E → Sym2 V) (S : Finset E) :
    FreeM (LEQuery E) (Finset E) := do
  let r ← boruvka ends S k
  if r.rest = ∅ then return r.chosen
  else
    let ends' := Sym2.map r.proj ∘ ends
    let sub := fun (ends'' : E → Sym2 V) (S' : Finset E) =>
      if _ : #S' < #S then linearMsf k ends'' S' else boruvkaMsf ends'' S'
    let res ← certificate (Config.derandomized 32 (by norm_num) sub)
      (Instance.root (support ends' r.rest) ends' r.rest)
    let U ← unsupportedEdges ends' res.forest r.rest
    let M ← sub ends' (res.forest ∪ U)
    return r.chosen ∪ M
termination_by #S

/-- A step in the proof of Theorem 4.1 of [KhannaPuttermanSong2026] (#8325): **correctness of
Algorithm 2** (§4, p. 26), for every number `k` of Borůvka steps. For distinct weights,
`Cslib.Query.linearMsf` computes the minimum spanning forest: `MSF(S) = chosen ∪ MSF(rest)` by the
Borůvka steps, `MSF(rest) = MSF(F ∪ U(F))` by filtering, and every exact call is correct by strong
induction on the number of edges or by the Borůvka-to-completion fallback. -/
theorem eval_linearMsf (k : ℕ) {W : Type} [LinearOrder W] {w : E → W}
    (hw : Function.Injective w) (ends : E → Sym2 V) (S : Finset E) :
    (linearMsf k ends S).eval (LEQuery.keyOracle w) = msf ends w S := by
  induction hn : #S using Nat.strong_induction_on generalizing ends S with
  | _ n ih =>
  subst hn
  have hsub : ∀ (ends'' : E → Sym2 V) (S' : Finset E), (if _ : #S' < #S then linearMsf k ends'' S'
      else boruvkaMsf ends'' S').eval (LEQuery.keyOracle w) = msf ends'' w S' := fun ends'' S' => by
    split
    · exact ih _ ‹_› _ _ rfl
    · exact eval_boruvkaMsf ends'' S' hw
  rw [linearMsf, FreeM.eval_bind]
  set r := (boruvka ends S k).eval (LEQuery.keyOracle w) with hr
  rw [msf_eq_union_boruvka ends S k w hw hr.symm]
  have hrest := hr ▸ isContraction_boruvka ends S k (LEQuery.keyOracle w)
  split
  · next h => rw [h, subset_empty.1 (msf_subset w), union_empty, FreeM.eval_pure]
  · set ends' := Sym2.map r.proj ∘ ends
    have hX : ∀ e ∈ r.rest, ∀ v ∈ ends' e, v ∈ support ends' r.rest := fun e he v hv =>
      mem_support.2 ⟨e, he, hrest.not_isDiag e he, hv⟩
    simp only [FreeM.eval_bind, FreeM.eval_pure, hsub]
    set sub := fun (ends'' : E → Sym2 V) (S' : Finset E) =>
      if _ : #S' < #S then linearMsf k ends'' S' else boruvkaMsf ends'' S'
    set res := (certificate (Config.derandomized 32 (by norm_num) sub)
      (Instance.root (support ends' r.rest) ends' r.rest)).eval (LEQuery.keyOracle w)
    have hs := sound_certificate hw
      (show (Config.derandomized 32 (by norm_num) sub).ExactMsf w from hsub)
      _ (Instance.wellFormed_root hX)
    have hF : IsAcyclic ends' (res.forest : Set E) :=
      (funext (Instance.root_ends (support ends' r.rest) ends' r.rest)) ▸ hs.forest_acyclic
    rw [eval_unsupportedEdges hw hF]
    exact congrArg (r.chosen ∪ ·) (msf_union_unsupported w hw hs.forest_subset)

/-! ### The comparison count -/

/-- The constant `C` of Lemma 3.1 for `γ = 32`
(`Cslib.Query.Certificate.certificate_derandomized_accounting`): the certificate procedure
leaves `|F| + |U(F)| + ∑ |E_i| ≤ 8 m / 32 + C √(m n)` edges. -/
private noncomputable def certC : ℝ :=
  Classical.choose (certificate_derandomized_accounting 32 (by norm_num))

private theorem exists_steps : ∃ k : ℕ, 32 * certC ^ 2 ≤ 2 ^ k :=
  (pow_unbounded_of_one_lt _ (by norm_num : (1 : ℝ) < 2)).imp fun _ h => h.le

/-- A step in the proof of Theorem 4.1 of [KhannaPuttermanSong2026] (#8325): **the number of
Borůvka steps** of Algorithm 2, a `k` with `32 C² ≤ 2 ^ k`, where `C` is the constant of Lemma 3.1
for `γ = 32` (`Cslib.Query.Certificate.certificate_derandomized_accounting`). The paper chooses
`k` with `C_{1/8} 2^{(1-k)/2} ≤ 3/8` (§4, p. 25); here `32 C² ≤ 2 ^ k` gives
`C √(m · 2m / 2 ^ k) ≤ m / 4`, which with `8 m / γ = m / 4` bounds the exact calls by `m / 2`
edges. -/
noncomputable def linearMsfSteps : ℕ :=
  Classical.choose exists_steps

private theorem linearMsfSteps_spec : 32 * certC ^ 2 ≤ 2 ^ linearMsfSteps :=
  Classical.choose_spec exists_steps

/-- With `32 C² ≤ 2 ^ k`, the exact calls of Algorithm 2 on `m` edges have at most `m / 2` edges:
`8 ρ / 32 + C √(ρ x) ≤ m / 2` when `ρ ≤ m` and `2 ^ k x ≤ 2 m`. -/
private theorem bound_le_half {C ρ x m : ℝ} {k : ℕ} (hk : 32 * C ^ 2 ≤ 2 ^ k) (hρ0 : 0 ≤ ρ)
    (hρ : ρ ≤ m) (hx0 : 0 ≤ x) (hx : 2 ^ k * x ≤ 2 * m) :
    8 * ρ / 32 + C * √(ρ * x) ≤ m / 2 := by
  have hm : 0 ≤ m := hρ0.trans hρ
  rcases le_or_gt C 0 with hC | hC
  · nlinarith [Real.sqrt_nonneg (ρ * x)]
  · have h1 : 32 * C ^ 2 * (ρ * x) ≤ 2 * m * m :=
      (mul_le_mul_of_nonneg_right hk (mul_nonneg hρ0 hx0)).trans
        (by nlinarith [mul_le_mul_of_nonneg_left hx hρ0])
    nlinarith [Real.sq_sqrt (mul_nonneg hρ0 hx0), Real.sqrt_nonneg (ρ * x),
      sq_nonneg (C * √(ρ * x) - m / 4)]

open scoped Classical in
/-- A step in the proof of Theorem 4.1 of [KhannaPuttermanSong2026] (#8325): **the comparison
count of Algorithm 2** (§4, pp. 25–26). With `k = Cslib.Query.linearMsfSteps` Borůvka steps,
`Cslib.Query.linearMsf` makes at most `D |S|` comparisons for distinct weights, for one absolute
constant `D`. By strong induction on `|S|`: every exact call has at most `|S| / 2` edges in all,
so the knot's guard never fails, and `T(m) ≤ c m + 2 c (m / 2)`. -/
theorem countQueries_linearMsf_le : ∃ D : ℝ, ∀ {V E W : Type} [DecidableEq V] [DecidableEq E]
    [LinearOrder W] (ends : E → Sym2 V) (S : Finset E) (w : E → W), Function.Injective w →
    ((linearMsf linearMsfSteps ends S).countQueries (LEQuery.keyOracle w) : ℝ) ≤ D * #S := by
  obtain ⟨C', hacc⟩ := Classical.choose_spec (certificate_derandomized_accounting 32 (by norm_num))
  set k := linearMsfSteps
  set c : ℝ := 2 * k + |C'| + 22
  have hc : 0 ≤ c := by positivity
  refine ⟨2 * c, fun {V E W} _ _ _ ends S w hw => ?_⟩
  induction hn : #S using Nat.strong_induction_on generalizing ends S with | _ n ih =>
  subst hn
  rw [linearMsf, FreeM.countQueries_bind]
  set r := (boruvka ends S k).eval (LEQuery.keyOracle w) with hr
  split
  · simp only [FreeM.countQueries_pure, add_zero]
    cast_nlinarith [countQueries_boruvka_le ends S k (LEQuery.keyOracle w), abs_nonneg C']
  · next hne =>
    set ends' := Sym2.map r.proj ∘ ends
    set msfSub := fun (ends'' : E → Sym2 V) (S' : Finset E) =>
      if _ : #S' < #S then linearMsf k ends'' S' else boruvkaMsf ends'' S'
    set cfg := Config.derandomized 32 (by norm_num) msfSub
    set root := Instance.root (support ends' r.rest) ends' r.rest
    have hexact : cfg.ExactMsf w := fun ends'' S' => by
      by_cases h : #S' < #S <;>
        simp [cfg, msfSub, h, eval_linearMsf k hw, eval_boruvkaMsf _ _ hw]
    have hrest : r.IsContraction ends S := hr ▸ isContraction_boruvka ends S k (LEQuery.keyOracle w)
    have hX : ∀ e ∈ r.rest, ∀ v ∈ ends' e, v ∈ support ends' r.rest := fun e he v hv =>
      mem_support.2 ⟨e, he, hrest.not_isDiag e he, hv⟩
    obtain ⟨hsize, hcost, -⟩ := hacc msfSub w _ ends' r.rest hw hexact hX (card_support_le _ _)
    have hs := sound_certificate hw hexact root (Instance.wellFormed_root hX)
    set F := ((certificate cfg root).eval (LEQuery.keyOracle w)).forest
    have hF : IsAcyclic ends' (F : Set E) := by
      simpa [root, funext (Instance.root_ends _ _ _)] using hs.forest_acyclic
    set U := unsupported ends' w F r.rest
    have hρ : (#r.rest : ℝ) ≤ #S := Nat.cast_le.2 (card_le_card hrest.rest_subset)
    have hF' : (#F : ℝ) ≤ #S :=
      (Nat.cast_le.2 (card_le_card (by simpa [root] using hs.forest_subset))).trans hρ
    have hxk := (Nat.mul_le_mul_left (2 ^ k)
      (card_support_boruvka_le ends S k (LEQuery.keyOracle w) hr.symm)).trans
      ((Nat.mul_div_le _ _).trans (card_support_le _ _))
    have hpos : (0 : ℝ) < #S :=
      Nat.cast_pos.2 (card_pos.2 ((ne_empty_iff_nonempty.1 hne).mono hrest.rest_subset))
    let sz cl := ((msfInputs cfg (LEQuery.keyOracle w) cl).map fun S' => (#S' : ℝ)).sum
    have hsz : ∀ cl, 0 ≤ sz cl := fun _ => List.sum_map_nonneg fun _ _ => Nat.cast_nonneg _
    set tot := ((calls cfg (LEQuery.keyOracle w) root).map sz).sum
    simp only [Nat.cast_ofNat] at hsize
    have htot_le : (#F : ℝ) + #U + tot ≤ #S / 2 :=
      hsize.trans (bound_le_half (C := certC) linearMsfSteps_spec (Nat.cast_nonneg _) hρ
        (Nat.cast_nonneg _) (by exact_mod_cast hxk))
    have hcalls : ((calls cfg (LEQuery.keyOracle w) root).map fun cl =>
        ((msfInputs cfg (LEQuery.keyOracle w) cl).map fun S' =>
          ((msfSub cl.ends S').countQueries (LEQuery.keyOracle w) : ℝ)).sum).sum ≤ 2 * c * tot := by
      simp only [tot, sz, ← List.sum_map_mul_left]
      refine List.sum_le_sum fun cl hcl => List.sum_le_sum fun S' hS' => ?_
      have hle : (#S' : ℝ) ≤ tot :=
        (List.single_le_sum_map (fun _ _ => Nat.cast_nonneg _) hS').trans
          (List.single_le_sum_map (fun cl _ => hsz cl) hcl)
      have h' : #S' < #S := Nat.cast_lt (α := ℝ).1 (by cast_linarith only [hle, htot_le, hpos])
      simpa only [msfSub, h', ↓reduceDIte] using ih _ h' cl.ends S' rfl
    have hfin : #(F ∪ U) < #S := Nat.cast_lt (α := ℝ).1 (by
      have htot0 : 0 ≤ tot := List.sum_map_nonneg fun cl _ => hsz cl
      cast_linarith only [card_union_le F U, htot_le, htot0, hpos])
    have hfinM : ((msfSub ends' (F ∪ U)).countQueries (LEQuery.keyOracle w) : ℝ) ≤
        2 * c * #(F ∪ U) := by
      simpa only [msfSub, hfin, ↓reduceDIte] using ih _ hfin ends' (F ∪ U) rfl
    simp only [FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero]
    rw [eval_unsupportedEdges hw hF]
    cast_nlinarith only [countQueries_boruvka_le ends S k (LEQuery.keyOracle w),
      countQueries_unsupportedEdges_le (w := w) hF r.rest, card_union_le F U,
      hcost, hcalls, hfinM, hρ, hF', htot_le, hc, le_abs_self C', abs_nonneg C']

/-! ### Theorem 4.1 -/

/-- **Theorem 4.1 of [KhannaPuttermanSong2026]** (§4, p. 25): the deterministic comparison
(decision-tree) complexity of minimum spanning forests is linear, `T*(m, n) = O(m)`. There is one
absolute constant `C` such that for every finite multigraph, given by `ends : E → Sym2 V` and its
edge set `S`, there is a comparison program `p` that, for every assignment `w` of distinct weights
to the edges, computes the minimum spanning forest of `S` with at most `C · |S|` comparisons.

How the statement maps to the source:

* **The comparison model.** `p : FreeM (LEQuery E) (Finset E)` is a decision tree whose internal
  nodes compare two edges, `w a ≤ w b`, and whose leaves are labelled by edge sets; `p.eval`
  follows the path that the answers of the oracle `LEQuery.keyOracle w` select, and
  `p.countQueries` counts the comparisons on that path, which is at most `C · |S|` for every
  assignment of distinct weights. Branches of `p` that no such assignment reaches may be deeper,
  but they can be pruned (replaced by an arbitrary leaf) without changing the output on any
  distinct-weight assignment, so the minimum depth of a correct comparison tree for the graph is
  at most `C · |S|`, which is what `T*` measures (p. 5).
  Computation between comparisons is free, as in the decision-tree model: the program's
  exhaustive searches for a schedule (Lemma 3.11) and a separating set (Claim 3.12) cost nothing.
* **Quantifiers and non-uniformity.** `C` comes first and is absolute. The program may depend on
  the graph (`p` is chosen after `ends` and `S`), but not on the weights (`w` and its type `W` are
  chosen after `p`), as in the definition of `T*(m, n) = max_H min_T depth(T)` on p. 5. In fact the
  witness is one program family, `Cslib.Query.linearMsf Cslib.Query.linearMsfSteps ends S`.
* **Graphs.** The paper's `T*` ranges over simple graphs with `m` edges and `n` vertices,
  including disconnected ones; here `ends` is any multigraph, with parallel edges and self-loops
  allowed, and the bound depends only on `m = |S|`, so it covers every `n`. Isolated vertices
  play no role.
* **Weights.** The weights are an injective `w : E → W` into any linear order: the paper assumes
  distinct weights, with ties broken by edge index (§2, p. 11). Taking `W : Type` (universe 0)
  is no restriction: injective weights into a linear order in any universe induce, by
  `LinearOrder.lift'`, a linear order on `E` whose comparison oracle gives the same answers, so
  the same path of `p` and the same `msf`. Neither is injectivity on all of `E`, rather than on
  `S`: `E` can be taken to be the graph's edge set. The minimum spanning forest is
  `Cslib.Multigraph.msf`, the edges whose ends the strictly lighter edges do not join; by
  `Cslib.Multigraph.isSpanningForest_msf` and `Cslib.Multigraph.sum_msf_le` it is a spanning
  forest of least total weight.

**Not proved: running time.** Theorem 1.1 and Corollary 4.2 of the paper (a deterministic
`O(m + n)`-time algorithm) combine this bound with the separately formalized
Pettie–Ramachandran Word-RAM algorithm (JACM 2002, Theorem 5.8, the paper's Theorem 2.6;
`Cslib.Algorithms.WordRAM.MinimumSpanningForest.optimalMSF_simpleGraph_isMST_spec`). That
combination is not proved here and stays open in #8624. Nothing here is a
running-time claim.

The proof assembles Algorithm 2 (`Cslib.Query.linearMsf`): its correctness for every number of
Borůvka steps (`Cslib.Query.eval_linearMsf`) and its comparison count by strong induction on the
number of edges (`Cslib.Query.countQueries_linearMsf_le`). -/
theorem exists_msf_program_countQueries_le : ∃ C : ℕ, ∀ {V E : Type} [DecidableEq V]
    [DecidableEq E] (ends : E → Sym2 V) (S : Finset E), ∃ p : FreeM (LEQuery E) (Finset E),
      ∀ {W : Type} [LinearOrder W] (w : E → W), Function.Injective w →
        p.eval (LEQuery.keyOracle w) = msf ends w S ∧
          p.countQueries (LEQuery.keyOracle w) ≤ C * #S := by
  obtain ⟨D, hD⟩ := countQueries_linearMsf_le
  exact ⟨⌈D⌉₊, fun {V E} _ _ ends S => ⟨linearMsf linearMsfSteps ends S,
    fun {W} _ w hw => ⟨eval_linearMsf _ hw ends S, by
      exact_mod_cast (hD ends S w hw).trans
        (mul_le_mul_of_nonneg_right (Nat.le_ceil D) (Nat.cast_nonneg _))⟩⟩⟩

end Cslib.Query
