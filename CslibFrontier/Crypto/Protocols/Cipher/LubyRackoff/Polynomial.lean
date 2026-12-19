/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.Cipher.LubyRackoff
public import CslibFrontier.Probability.HashFamily.Polynomial
public import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Crypto.Primitives.PRF.KWiseIndependent
import CslibFrontier.Crypto.Primitives.PRF.ToPRG
import CslibFrontier.Probability.KWiseIndependent.Polynomial
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.UniformEmbedding
import CslibFrontier.Tactic.UniformRelabel

/-!
# Tuple distance for iterated polynomial Feistel permutations

The iterated permutation is defined over any ring. Over a finite field,
apply the three-round PRP bound with independent polynomial round functions. The
distinguisher queries a prescribed tuple and tests the event attaining statistical
distance. Uniform embeddings are stationary under every permutation, so the common
kernel bound amplifies the estimate under independent composition.
-/

public section

namespace Cslib.Crypto.LubyRackoff

open Cslib.Probability Finset
open scoped NNReal ENNReal Cslib.Probability.PMF

open Classical in
private noncomputable def tupleDistinguisher {D : Type} {k : ℕ} (x : Fin k ↪ D)
    (S : Finset (Fin k → D)) : ProbOracleComp (fun _ : D => D) Bool := do
  let ys ← PRF.queryPoints (R := D) x
  pure (decide (ys ∈ S))

private theorem isQueryBounded_tupleDistinguisher {D : Type} {k : ℕ} (x : Fin k ↪ D)
    (S : Finset (Fin k → D)) :
    (tupleDistinguisher x S).IsQueryBounded k :=
  OracleComp.IsCostBounded.bind (PRF.isQueryBounded_queryPoints (R := D) x) fun _ => .pure _ 0

open Classical in
private theorem eval_tupleDistinguisher {D : Type} {k : ℕ} (x : Fin k ↪ D)
    (S : Finset (Fin k → D)) (π : D → D) :
    OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle fun q => PMF.pure (π q))
        (tupleDistinguisher x S) =
      PMF.pure (decide ((fun i : Fin k => π (x i)) ∈ S)) := by
  unfold tupleDistinguisher
  rw [OracleComp.interpret_bind, ProbOracleComp.interpret_pure_eq_eval_run _ π,
    PRF.run_queryPoints, ProbComp.eval_pure, Probability.PMF.monad_bind_eq_bind,
    PMF.pure_bind, OracleComp.interpret_pure]
  rfl

/-- **3-round Luby–Rackoff with `r`-wise independent polynomial round functions (`F`):**
every adaptive `Q`-query PRP adversary (`3 * Q ≤ r`) has distinguishing advantage at most
`2 * Q.choose 2 / |F| + Q.choose 2 / |F| ^ 2`. -/
theorem feistel3_polyHash_prpAdvantage_le {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (r : ℕ)
    {A : PRF.Adversary (F × F) (F × F)} {Q : ℕ}
    (hQ : A.IsQueryBounded Q) (h3Q : 3 * Q ≤ r) :
    (PRP.advantage
        (LubyRackoff.feistel3Cipher (polynomialHash : (Fin r → F) → F → F)) A : ℝ) ≤
      2 * (Q.choose 2 : ℝ) * (Fintype.card F : ℝ)⁻¹ +
        (Q.choose 2 : ℝ) * ((Fintype.card F : ℝ)⁻¹) ^ 2 := by
  have hprp := LubyRackoff.prpAdvantage_feistel3Cipher_le
    (polynomialHash : (Fin r → F) → F → F) hQ
  have hzero : ∀ j : ℕ, (PRF.advantage (polynomialHash : (Fin r → F) → F → F)
      (LubyRackoff.feistel3Reduction _ j A) : ℝ) = 0 := fun j => by
    have hb := LubyRackoff.isQueryBounded_feistel3Reduction
      (polynomialHash : (Fin r → F) → F → F) j hQ
    simpa using congrArg NNReal.toReal
      (PRF.prfAdvantage_eq_zero_of_isKWiseIndependentHash
        (isKWiseIndependentHash_polynomialHash r) hb h3Q)
  simp only [hzero, Finset.sum_const_zero, zero_add] at hprp
  exact hprp

open Classical in
private theorem map_perm_toOuterMeasure_toReal {ι D : Type} [Finite ι] [Finite D]
    {k : ℕ} (μ : PMF ι) (permOf : ι → Equiv.Perm D) (x : Fin k ↪ D)
    (E : Finset (Fin k ↪ D)) :
    let S : Finset (Fin k → D) := E.image fun y : Fin k ↪ D => (y : Fin k → D)
    ((μ.bind fun i => OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle fun q => PMF.pure (permOf i q))
        (tupleDistinguisher x S)) true).toReal =
      ((μ.map fun i => x.trans (permOf i).toEmbedding).toOuterMeasure
        (E : Set (Fin k ↪ D))).toReal := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite D
  intro S
  simp_rw [eval_tupleDistinguisher]
  rw [Probability.PMF.bind_apply_toReal, PMF.toOuterMeasure_map_apply,
    Probability.PMF.toOuterMeasure_apply_toReal]
  refine Finset.sum_congr rfl fun i _ => ?_
  have him : (fun j : Fin k => permOf i (x j)) ∈ S ↔ x.trans (permOf i).toEmbedding ∈ E := by
    simp only [S, mem_image]
    constructor
    · rintro ⟨y, hy, hyEq⟩
      convert hy using 1
      ext j
      exact (congrFun hyEq j).symm
    · intro hy
      exact ⟨x.trans (permOf i).toEmbedding, hy, rfl⟩
  by_cases hi : x.trans (permOf i).toEmbedding ∈ E
  · simp [him.mpr hi, PMF.pure_apply, hi]
  · simp [mt him.mp hi, PMF.pure_apply, hi]

open Classical in
private theorem tuple_dist_le_prpAdvantage {Key D : Type} [Fintype Key] [Nonempty Key]
    [Fintype D] [DecidableEq D] {k : ℕ} (cipher : Key → Equiv.Perm D) (x : Fin k ↪ D) :
    let _ : Nonempty (Fin k ↪ D) := ⟨x⟩
    let μ := (PMF.uniformOfFintype Key).map fun key => x.trans (cipher key).toEmbedding
    let q := PMF.uniformOfFintype (Fin k ↪ D)
    let E : Finset (Fin k ↪ D) := Finset.univ.filter fun y => (q y).toReal < (μ y).toReal
    let S : Finset (Fin k → D) := E.image fun y : Fin k ↪ D => ⇑y
    dist μ q ≤ (PRP.advantage cipher (tupleDistinguisher x S) : ℝ) := by
  intro _ μ q E S
  have hreal : (ProbComp.eval (PRP.realExperiment cipher (tupleDistinguisher x S)) true).toReal =
      (μ.toOuterMeasure (E : Set _)).toReal := by
    rw [PRP.realExperiment, PRF.eval_realExperiment]
    convert map_perm_toOuterMeasure_toReal (PMF.uniformOfFintype Key) cipher x E
  have hideal : (ProbComp.eval (PRP.idealExperiment (tupleDistinguisher x S)) true).toReal =
      (q.toOuterMeasure (E : Set _)).toReal := by
    rw [PRP.eval_idealExperiment]
    have hq := map_perm_toOuterMeasure_toReal (PMF.uniformOfFintype (Equiv.Perm D)) id x E
    have hmap_q : (PMF.uniformOfFintype (Equiv.Perm D)).map
        (fun i : Equiv.Perm D => x.trans (id i).toEmbedding) = q :=
      uniformPerm_map_embedding_eq_uniform x
    rw [hmap_q] at hq
    convert hq
    rfl
  have hE_eq : {a | (q a).toReal < (μ a).toReal} = (E : Set _) := by
    ext a
    simp [E]
  have hsub_le : dist μ q ≤
      |(ProbComp.eval (PRP.realExperiment cipher (tupleDistinguisher x S)) true).toReal -
        (ProbComp.eval (PRP.idealExperiment (tupleDistinguisher x S)) true).toReal| := by
    rw [Probability.PMF.dist_eq_toOuterMeasure_toReal_sub, hE_eq, ← hreal, ← hideal]
    exact le_abs_self _
  rw [PRP.advantage, Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability]
  exact hsub_le

/-- **Single 3-round Feistel `k`-tuple distance bound:** over `F × F`, mapping a
`k`-tuple of distinct inputs (`3 * k ≤ r`) through 3-round Feistel with degree-`< r` polynomial
round functions yields a distribution within statistical distance
`2 * k.choose 2 / |F| + k.choose 2 / |F| ^ 2` of a uniform `k`-tuple of distinct elements. -/
theorem feistel3_polyHash_tuple_dist_le {F : Type} [Field F] [Fintype F]
    (r k : ℕ) (h3k : 3 * k ≤ r)
    (x : Fin k ↪ F × F) :
    let _ : Nonempty (Fin k ↪ F × F) := ⟨x⟩
    let round := (polynomialHash : (Fin r → F) → F → F)
    dist ((PMF.uniformOfFintype (Fin 3 → Fin r → F)).map fun keys =>
        x.trans (LubyRackoff.feistel3Cipher round keys).toEmbedding)
      (PMF.uniformOfFintype (Fin k ↪ F × F)) ≤
      2 * (k.choose 2 : ℝ) / Fintype.card F +
        (k.choose 2 : ℝ) / Fintype.card F ^ 2 := by
  classical
  intro _ round
  let cipher := LubyRackoff.feistel3Cipher round
  let μ := (PMF.uniformOfFintype (Fin 3 → Fin r → F)).map fun keys =>
    x.trans (cipher keys).toEmbedding
  let q := PMF.uniformOfFintype (Fin k ↪ F × F)
  let S : Finset (Fin k → F × F) :=
    (Finset.univ.filter fun y => (q y).toReal < (μ y).toReal).image fun y : Fin k ↪ _ => ⇑y
  have hdist := tuple_dist_le_prpAdvantage cipher x
  have hadv := feistel3_polyHash_prpAdvantage_le r (isQueryBounded_tupleDistinguisher x S) h3k
  simpa only [div_eq_mul_inv, inv_pow] using hdist.trans hadv

private theorem polynomialHash_neg {R : Type*} [Ring R] {r : ℕ} (c : Fin r → R) :
    polynomialHash (-c) = fun x => -polynomialHash c x := by
  funext x
  simp [polynomialHash, Finset.sum_neg_distrib]

/-- **Single 3-round Feistel inverse `k`-tuple distance bound:** over `F × F`, the inverse
permutation `(feistel3Cipher polynomialHash keys).symm` satisfies the same `k`-tuple statistical
distance bound as the forward permutation. -/
theorem feistel3_polyHash_symm_tuple_dist_le {F : Type} [Field F] [Fintype F]
    (r k : ℕ) (h3k : 3 * k ≤ r) (x : Fin k ↪ F × F) :
    let _ : Nonempty (Fin k ↪ F × F) := ⟨x⟩
    let round := (polynomialHash : (Fin r → F) → F → F)
    dist ((PMF.uniformOfFintype (Fin 3 → Fin r → F)).map fun keys =>
        x.trans (feistel3Cipher round keys).symm.toEmbedding)
      (PMF.uniformOfFintype (Fin k ↪ F × F)) ≤
      2 * (k.choose 2 : ℝ) / Fintype.card F +
        (k.choose 2 : ℝ) / Fintype.card F ^ 2 := by
  classical
  intro _ round
  let swapEmb : Equiv.Perm (Fin k ↪ F × F) :=
    (Equiv.refl (Fin k)).embeddingCongr (Equiv.prodComm F F)
  let x' : Fin k ↪ F × F := swapEmb x
  let keyInv : Equiv.Perm (Fin 3 → Fin r → F) :=
    { toFun := fun keys i => -keys i.rev
      invFun := fun keys i => -keys i.rev
      left_inv := fun keys => by
        funext i
        simp
      right_inv := fun keys => by
        funext i
        simp }
  have hrel (keys : Fin 3 → Fin r → F) :
      x.trans (feistel3Cipher round keys).symm.toEmbedding =
        swapEmb (x'.trans (feistel3Cipher round (keyInv keys)).toEmbedding) := by
    have hconj := feistel3_symm_eq_conj (round (keys 0)) (round (keys 1)) (round (keys 2))
    have hr0 : (fun y => -round (keys 2) y) = round (keyInv keys 0) := (polynomialHash_neg _).symm
    have hr1 : (fun y => -round (keys 1) y) = round (keyInv keys 1) := (polynomialHash_neg _).symm
    have hr2 : (fun y => -round (keys 0) y) = round (keyInv keys 2) := (polynomialHash_neg _).symm
    refine DFunLike.ext _ _ fun i => ?_
    change (feistel3 (round (keys 0)) (round (keys 1)) (round (keys 2))).symm (x i) = _
    rw [hconj, hr0, hr1, hr2]
    rfl
  have hmap1 :
      ((PMF.uniformOfFintype (Fin 3 → Fin r → F)).map fun keys =>
          x.trans (feistel3Cipher round keys).symm.toEmbedding) =
        ((PMF.uniformOfFintype (Fin 3 → Fin r → F)).map fun keys =>
          x'.trans (feistel3Cipher round keys).toEmbedding).map swapEmb := by
    relabel_uniform keyInv with keys
    exact hrel keys
  rw [hmap1, ← PMF.uniformOfFintype_map_equiv swapEmb]
  exact (Probability.PMF.dist_map_le _ _ swapEmb).trans
    (feistel3_polyHash_tuple_dist_le r k h3k x')

/-- Composing `t` independent 3-round Feistel networks over `R × R`, each driven by
`3` degree-`< r` polynomials over `R`. -/
@[expose] def feistel3IterPerm {R : Type} [Ring R] (r : ℕ) :
    (t : ℕ) → (Fin t → Fin 3 → Fin r → R) → Equiv.Perm (R × R)
  | 0, _ => 1
  | t + 1, ks =>
    LubyRackoff.feistel3Cipher (polynomialHash : (Fin r → R) → R → R) (ks 0) *
      feistel3IterPerm r t (Fin.tail ks)

private theorem feistel3IterPerm_law {R : Type} [Ring R] [Fintype R] (r t : ℕ) :
    let round := feistel3Cipher (polynomialHash : (Fin r → R) → R → R)
    (PMF.uniformOfFintype (Fin t → Fin 3 → Fin r → R)).map (feistel3IterPerm r t) =
      composePermDist t (fun _ => (PMF.uniformOfFintype (Fin 3 → Fin r → R)).map round) := by
  intro round
  induction t with
  | zero =>
    rw [composePermDist_zero]
    exact PMF.map_const _ (Equiv.refl _)
  | succ t ih =>
    rw [composePermDist_succ, ← ih]
    simp only [PMF.bind_map, PMF.map_comp, Function.comp_def]
    relabel_uniform ← ((Equiv.prodComm _ _).trans (Fin.consEquiv _))

/-- **Iterated Luby–Rackoff `k`-tuple distance bound:** composing `t ≥ 1` independent 3-round
Feistel permutations (`3 * k ≤ r`) reduces the statistical distance of any `k`-tuple from uniform
to `(1 / 2) * (2 * δ) ^ t`, where `δ = 2 * k.choose 2 / |F| + k.choose 2 / |F| ^ 2`. -/
theorem feistel3IterPerm_tuple_dist_le {F : Type} [Field F] [Fintype F]
    (r t k : ℕ) (ht : 1 ≤ t) (h3k : 3 * k ≤ r)
    (x : Fin k ↪ F × F) :
    let _ : Nonempty (Fin k ↪ F × F) := ⟨x⟩
    let δ : ℝ := 2 * (k.choose 2 : ℝ) / Fintype.card F +
        (k.choose 2 : ℝ) / Fintype.card F ^ 2
    dist ((PMF.uniformOfFintype (Fin t → Fin 3 → Fin r → F)).map fun ks =>
        x.trans (feistel3IterPerm r t ks).toEmbedding)
      (PMF.uniformOfFintype (Fin k ↪ F × F)) ≤
      (1 / 2 : ℝ) * (2 * δ) ^ t := by
  let _ : Nonempty (Fin k ↪ F × F) := ⟨x⟩
  intro _ δ
  let ρ := (PMF.uniformOfFintype (Fin 3 → Fin r → F)).map
    (feistel3Cipher (polynomialHash : (Fin r → F) → F → F))
  have h := dist_permTupleKernel_composePermDist_le ht (fun _ => ρ) (δ := δ) (T := Fin k)
    (fun _ y => by
      rw [permTupleKernel_eq, PMF.map_comp]
      exact feistel3_polyHash_tuple_dist_le r k h3k y) x
  rw [permTupleKernel_eq, ← feistel3IterPerm_law r t, PMF.map_comp] at h
  exact h

end Cslib.Crypto.LubyRackoff
