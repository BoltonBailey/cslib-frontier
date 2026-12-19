/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.IdealCipher.PGV64.Basic

import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Notation
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Group-1 PGV schemes: compression collision and preimage resistance

[BlackRogawayShrimpton2002] (Section 3, Lemma 3.3, p. 9; Section 6, Lemma 6.3, p. 12; and the
fixed-target discussion in Section 2, p. 8) prove that the 12 *group-1* PGV compression functions
are collision resistant and preimage resistant in the ideal-cipher model. (Iterated hash bounds
Theorems 3.1 and 6.1 for all 12 schemes, including the four `keyArg = .h` schemes `f₁`–`f₄`, are
not proved here; see `PGV64.Iterated` for quadratic fixed-IV bounds covering the eight
`keyArg ≠ .h` group-1 schemes `f₅`–`f₁₂`.)

For a group-1 scheme `f(h, m) = E_a(b) + c` over blocks of order `2`, the map `(h, m) ↦ (a, b)` is
a bijection and the mask is `c = b` or `c = a + b`. Hence `f` is Davies–Meyer `(a, b) ↦ E'_a(b) + b`
for the twisted cipher `E'_k = E_k + δ(k)` with `δ(k) ∈ {0, k}`; twisting is a bijection of the
cipher space, so collision and preimage finders transfer to Davies–Meyer through an oracle
substitution. The Davies–Meyer collision bound is `daviesMeyer_collisionGame_le`. For preimages,
we fix the finder's coins, append the final forward query, and run against the exact lazy
sampler: each fresh answer is uniform over at least `|B| - Q` unused values and the digest is
injective in it, so each of the `Q + 1` queries hits the target with probability at most
`1 / (|B| - Q)`.

## Main results

* `pgvGroup1_collision_le`: group-1 free-start compression collision bound `2 · C(Q + 2, 2) / |B|`
  ([BlackRogawayShrimpton2002], Section 3, Lemma 3.3, p. 9, without the `f(h, m) = h₀` disjunct,
  and with explicit `Q + 2` query accounting, via `daviesMeyer_collisionGame_le`).
* `pgvGroup1_preimage_le`: group-1 fixed-target compression preimage bound `2 (Q + 1) / |B|`
  ([BlackRogawayShrimpton2002], Section 2, p. 8, and Section 6, Lemma 6.3, p. 12).
* `pgvGroup1_inversion_le`: group-1 compression inversion bound `2 (Q + 1) / |B|`
  ([BlackRogawayShrimpton2002], Section 6, Lemma 6.3, p. 12).

## References

* [J. Black, P. Rogaway, and T. Shrimpton, *Black-Box Analysis of the Block-Cipher-Based
  Hash-Function Constructions from PGV*][BlackRogawayShrimpton2002], CRYPTO 2002, pp. 320–335
  (full version, May 31, 2002, Section 2, p. 8; Section 3, Lemma 3.3, p. 9; Section 6, Lemma 6.3,
  p. 12).
* [J. Black, P. Rogaway, T. Shrimpton, and M. Stam, *An Analysis of the Blockcipher-Based Hash
  Functions from PGV*][BlackRogawayShrimptonStam2010], J. Cryptology 23(4), pp. 519–545, 2010.
-/

public section

namespace Cslib.IdealCipher

open Cslib Cslib.OracleComp Cslib.RandomPermutation
open Cslib.Crypto.BlockCipherCompression Cslib.Probability
open scoped ENNReal

variable {B : Type}

/-! ### Group-1 schemes are twisted Davies–Meyer -/

/-- The mask offset of a scheme: the mask is the cipher input plus `pgvTwist s a`, where `a` is the
key value (`0` when the mask is the input, `a` otherwise). -/
private def pgvTwist [Zero B] (s : PGVScheme) (k : B) : B :=
  if s.maskArg = s.inputArg then 0 else k

/-- The key/input pair `(a, b)` of scheme `s` at `(h, m)`. -/
private def pgvKeyInput [Add B] (v₀ : B) (s : PGVScheme) (p : B × B) : B × B :=
  (s.keyArg.eval v₀ p.1 p.2, s.inputArg.eval v₀ p.1 p.2)

/-- The twisted cipher `E'_k(x) = E_k(x) + δ(k)` as a bijection of the cipher space. -/
private def pgvTwistCipher [AddCommGroup B] (s : PGVScheme) :
    (B → Equiv.Perm B) ≃ (B → Equiv.Perm B) where
  toFun E k := (E k).trans (Equiv.addRight (pgvTwist s k))
  invFun E k := (E k).trans (Equiv.addRight (-pgvTwist s k))
  left_inv E := funext fun k => Equiv.ext fun x => by simp
  right_inv E := funext fun k => Equiv.ext fun x => by simp

/-- For a group-1 scheme over blocks of order `2`, the mask is the input plus the twist. -/
private theorem maskArg_eval_eq [AddCommGroup B] (hB : ∀ x : B, x + x = 0) (v₀ : B) {s : PGVScheme}
    (hs : s ∈ pgvGroup1) (h m : B) :
    s.maskArg.eval v₀ h m = s.inputArg.eval v₀ h m + pgvTwist s (s.keyArg.eval v₀ h m) := by
  have hB' : ∀ x y : B, x + (x + y) = y := fun x y => by rw [← add_assoc, hB, zero_add]
  obtain ⟨a, b, c⟩ := s
  simp only [pgvGroup1, Finset.mem_filter, Finset.mem_univ, true_and] at hs
  obtain ⟨ha, hb, hc, hba, hca⟩ := hs
  cases a <;> cases b <;> cases c <;> simp_all [pgvTwist, add_comm, add_left_comm]

/-- A group-1 scheme over blocks of order `2` is Davies–Meyer on `(a, b)` under the twisted
cipher. -/
private theorem pgvCompress_eq_daviesMeyer [AddCommGroup B] (hB : ∀ x : B, x + x = 0) (v₀ : B)
    {s : PGVScheme} (hs : s ∈ pgvGroup1) (E : B → Equiv.Perm B) (p : B × B) :
    pgvCompress v₀ s E p = daviesMeyer (pgvTwistCipher s E) (pgvKeyInput v₀ s p) := by
  simp only [pgvCompress, daviesMeyer, pgvTwistCipher, pgvKeyInput, Equiv.coe_fn_mk,
    Equiv.trans_apply, Equiv.coe_addRight, maskArg_eval_eq hB v₀ hs]
  abel

/-- `pgvKeyInput` is injective for decodable schemes. -/
private theorem pgvKeyInput_injective [AddCommGroup B] (v₀ : B) {s : PGVScheme}
    (hs : s.IsDecodable) : Function.Injective (pgvKeyInput v₀ s) :=
  fun ⟨p₁, p₂⟩ ⟨q₁, q₂⟩ hpq => by
    rw [← PGVScheme.decode_eval_eq hs v₀ p₁ p₂, ← PGVScheme.decode_eval_eq hs v₀ q₁ q₂]
    exact congrArg (fun r : B × B => s.decode r.1 r.2) hpq

/-! ### Transferring collision finders -/

/-- Simulate the cipher `E` through queries to the twisted cipher `E'_k = E_k + δ(k)`. -/
private def pgvTwistHandler [AddCommGroup B] (s : PGVScheme) :
    (q : Query B B) → ProbOracleComp (Spec B B) (Spec B B q)
  | (k, .forward x) =>
    (· - pgvTwist s k) <$> ProbOracleComp.query (spec := Spec B B) (k, .forward x)
  | (k, .inverse y) => ProbOracleComp.query (spec := Spec B B) (k, .inverse (y + pgvTwist s k))

/-- Each simulated query makes one twisted-cipher query. -/
private theorem isQueryBounded_pgvTwistHandler [AddCommGroup B] (s : PGVScheme) (q : Query B B) :
    (pgvTwistHandler s q).IsQueryBounded 1 := by
  obtain ⟨k, x | y⟩ := q
  · exact (isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)
  · exact ProbOracleComp.IsQueryBounded.query _

/-- The Davies–Meyer collision finder obtained from a group-1 collision finder `A`. -/
private def pgvToDMFinder [AddCommGroup B] (v₀ : B) (s : PGVScheme) (A : CollisionFinder B B) :
    ProbOracleComp (Spec B B) ((B × B) × (B × B)) :=
  (fun x : (B × B) × (B × B) => (pgvKeyInput v₀ s x.1, pgvKeyInput v₀ s x.2)) <$>
    ProbOracleComp.simulate (pgvTwistHandler s) A

/-- The reduction preserves the query bound. -/
private theorem isQueryBounded_pgvToDMFinder [AddCommGroup B] (v₀ : B) (s : PGVScheme)
    {A : CollisionFinder B B} {Q : ℕ} (hQ : A.IsQueryBounded Q) :
    (pgvToDMFinder v₀ s A).IsQueryBounded Q :=
  (isCostBounded_map_iff _ _ _).mpr
    (ProbOracleComp.IsQueryBounded.simulate (isQueryBounded_pgvTwistHandler s) hQ)

/-- Answering simulated queries with the twisted cipher answers them with the original one. -/
private theorem interpret_pgvTwistHandler [AddCommGroup B] (s : PGVScheme) (E : B → Equiv.Perm B)
    (q : Query B B) :
    interpret (sumHandler ProbComp.unifOracle fun (q : Query B B) =>
      PMF.pure (evalPerm (pgvTwistCipher s E q.1) q.2)) (pgvTwistHandler s q) =
      PMF.pure (evalPerm (E q.1) q.2) := by
  obtain ⟨k, x | y⟩ := q <;>
    simp [pgvTwistHandler, pgvTwistCipher, interp_norm, pmf_norm]

variable [Fintype B] [DecidableEq B]

/-- The collision game of a group-1 scheme equals the Davies–Meyer collision game of the reduced
finder `pgvToDMFinder`. -/
private theorem collisionGame_pgvCompress_eq [AddCommGroup B] (hB : ∀ x : B, x + x = 0) (v₀ : B)
    {s : PGVScheme} (hs : s ∈ pgvGroup1) (A : CollisionFinder B B) :
    collisionGame (pgvCompress v₀ s) A =
      collisionGame (daviesMeyer (K := B) (B := B)) (pgvToDMFinder v₀ s A) := by
  unfold collisionGame
  rw [IdealCipher.complete_nil, PMF.pi_uniformOfFintype]
  relabel_uniform (pgvTwistCipher s) with E
  rw [pgvToDMFinder, interpret_map, ProbOracleComp.interpret_simulate]
  simp_rw [interpret_pgvTwistHandler]
  rw [PMF.monad_map_eq_map, PMF.map_comp]
  refine congrArg (fun f => PMF.map f _) (funext fun x => ?_)
  have hinj := pgvKeyInput_injective v₀ (isDecodable_of_mem_pgvGroup1 hs)
  simp [collides, pgvCompress_eq_daviesMeyer hB v₀ hs, hinj.eq_iff]

/-- **Group-1 compression collision resistance** ([BlackRogawayShrimpton2002], Section 3,
Lemma 3.3, p. 9): for each of the 12 group-1 PGV schemes over blocks of order `2`, every randomized
adaptive free-start collision finder making at most `Q` forward and inverse ideal-cipher queries
outputs two distinct colliding inputs `(h, m) ≠ (h', m')` with probability at most
`2 · C(Q + 2, 2) / |B| = (Q + 2)(Q + 1) / |B|` (unlike Definition 2.2 in BRS, `collisionGame` does
not award a win for a single input hashing to `h₀`, and counts the `2` final evaluation queries
explicitly on top of `Q`). -/
theorem pgvGroup1_collision_le [AddCommGroup B] (hB : ∀ x : B, x + x = 0) (v₀ : B)
    {s : PGVScheme} (hs : s ∈ pgvGroup1) {A : CollisionFinder B B} {Q : ℕ}
    (hQ : A.IsQueryBounded Q) :
    Pr[collisionGame (pgvCompress v₀ s) A] ≤
      2 * ((Q + 2).choose 2 : ℝ) * (Fintype.card B : ℝ)⁻¹ := by
  rw [collisionGame_pgvCompress_eq hB v₀ hs]
  exact daviesMeyer_collisionGame_le (isQueryBounded_pgvToDMFinder v₀ s hQ)

/-! ### Transferring preimage finders -/

omit [Fintype B] [DecidableEq B] in
/-- Running the substituted adversary against the twisted cipher is running it against `E`. -/
private theorem icRun_simulate_pgvTwistHandler [AddCommGroup B] (s : PGVScheme)
    (E : B → Equiv.Perm B) {α : Type} (A : ProbOracleComp (Spec B B) α) :
    icRun (pgvTwistCipher s E) (ProbOracleComp.simulate (pgvTwistHandler s) A) = icRun E A := by
  rw [icRun, ProbOracleComp.interpret_simulate]
  simp_rw [interpret_pgvTwistHandler]
  rfl

omit [Fintype B] [DecidableEq B] in
/-- The Davies–Meyer preimage finder obtained from a group-1 preimage finder `A`. -/
private def pgvToDMInverter [AddCommGroup B] (v₀ : B) (s : PGVScheme)
    (A : ProbOracleComp (Spec B B) (B × B)) : ProbOracleComp (Spec B B) (B × B) :=
  pgvKeyInput v₀ s <$> ProbOracleComp.simulate (pgvTwistHandler s) A

omit [Fintype B] [DecidableEq B] in
/-- The preimage reduction preserves the query bound. -/
private theorem isQueryBounded_pgvToDMInverter [AddCommGroup B] (v₀ : B) (s : PGVScheme)
    {A : ProbOracleComp (Spec B B) (B × B)} {Q : ℕ} (hQ : A.IsQueryBounded Q) :
    (pgvToDMInverter v₀ s A).IsQueryBounded Q :=
  (isCostBounded_map_iff _ _ _).mpr
    (ProbOracleComp.IsQueryBounded.simulate (isQueryBounded_pgvTwistHandler s) hQ)

/-- The preimage game of a group-1 scheme equals the Davies–Meyer preimage game of the reduced
finder `pgvToDMInverter`. -/
private theorem pgvPreimageGame_pgvCompress_eq [AddCommGroup B] (hB : ∀ x : B, x + x = 0)
    (v₀ σ : B) {s : PGVScheme} (hs : s ∈ pgvGroup1) (A : ProbOracleComp (Spec B B) (B × B)) :
    pgvPreimageGame (pgvCompress v₀ s) σ A =
      pgvPreimageGame (daviesMeyer (K := B) (B := B)) σ (pgvToDMInverter v₀ s A) := by
  unfold pgvPreimageGame
  rw [IdealCipher.complete_nil, PMF.pi_uniformOfFintype]
  relabel_uniform (pgvTwistCipher s) with E
  have hmap : icRun (pgvTwistCipher s E) (pgvKeyInput v₀ s <$>
      ProbOracleComp.simulate (pgvTwistHandler s) A) = (icRun E A).map (pgvKeyInput v₀ s) := by
    rw [icRun, interpret_map, ← icRun, icRun_simulate_pgvTwistHandler]
    rfl
  rw [pgvToDMInverter, hmap, PMF.map_comp]
  refine congrArg (fun f => PMF.map f _) (funext fun p => ?_)
  simp [pgvCompress_eq_daviesMeyer hB v₀ hs]

/-! ### Davies–Meyer preimage resistance via the exact lazy sampler -/

/-- Wrap a coin-fixed preimage finder with the final forward query evaluating Davies–Meyer on its
output and testing the digest against `σ`. -/
private def dmPreimageProgram [Add B] (σ : B) (C : OracleComp (Spec B B) (B × B)) :
    OracleComp (Spec B B) Bool := do
  let p ← C
  let y ← query (spec := Spec B B) (p.1, PermQuery.forward p.2)
  return decide (y + p.2 = σ)

omit [Fintype B] in
/-- The final forward query adds `1` to the query bound. -/
private theorem isQueryBounded_dmPreimageProgram [Add B] (σ : B)
    {C : OracleComp (Spec B B) (B × B)} {Q : ℕ} (hQ : IsQueryBounded C Q) :
    IsQueryBounded (dmPreimageProgram σ C) (Q + 1) :=
  IsCostBounded.bind hQ fun _ =>
    IsCostBounded.bind (IsCostBounded.query _) fun _ => IsCostBounded.pure _ 0

/-- The Davies–Meyer preimage game averages, over the finder's private coins, the coin-fixed
`dmPreimageProgram` against uniformly random independent permutations. -/
private theorem pgvPreimageGame_daviesMeyer_eq [Add B] (σ : B)
    (A : ProbOracleComp (Spec B B) (B × B)) :
    pgvPreimageGame (daviesMeyer (K := B) (B := B)) σ A =
      (ProbOracleComp.coinLaw A).bind fun ω =>
        (PMF.pi (fun _ : B => PMF.uniformOfFintype (Equiv.Perm B))).bind fun E =>
          interpret (fun (q : Query B B) => PMF.pure (evalPerm (E q.1) q.2))
            (dmPreimageProgram σ (ProbOracleComp.fixCoins A ω)) := by
  unfold pgvPreimageGame icRun dmPreimageProgram
  rw [IdealCipher.complete_nil]
  simp_rw [← fun E : B → Equiv.Perm B =>
    ProbOracleComp.bind_interpret_fixCoins A fun (q : Query B B) => evalPerm (E q.1) q.2,
    PMF.map_bind]
  pmf_swap with ω E
  simp only [evalPerm_forward, interp_norm, pmf_norm, daviesMeyer]
  rfl

/-- Some cache entry `(x, y)`, under some key, has Davies–Meyer digest `y + x = σ`. -/
private def DMHits [Add B] (σ : B) (st : B → Cache B) : Prop :=
  ∃ k, ∃ e ∈ st k, e.2 + e.1 = σ

omit [Fintype B] [DecidableEq B] in
private theorem not_dmHits_nil [Add B] (σ : B) : ¬DMHits σ (fun _ : B => ([] : Cache B)) := by
  rintro ⟨_, _, he, _⟩
  exact List.not_mem_nil he

omit [Fintype B] in
private theorem dmHits_update [Add B] {σ : B} {st : B → Cache B} {k : B} {e : B × B}
    (h : DMHits σ (Function.update st k (e :: st k))) : DMHits σ st ∨ e.2 + e.1 = σ := by
  obtain ⟨k', e', he', hσ⟩ := h
  by_cases hk : k' = k
  · subst hk
    rcases List.mem_cons.mp (by simpa using he') with rfl | he'
    · exact Or.inr hσ
    · exact Or.inl ⟨k', e', he', hσ⟩
  · rw [Function.update_of_ne hk] at he'
    exact Or.inl ⟨k', e', he', hσ⟩

omit [Fintype B] [DecidableEq B] in
private theorem digest_toCacheEntry_injective [AddCommGroup B] (pq : PermQuery B) :
    Function.Injective fun a : B =>
      (PermQuery.toCacheEntry ⟨pq, a⟩).2 + (PermQuery.toCacheEntry ⟨pq, a⟩).1 := by
  cases pq <;> intro a b h <;> simpa [PermQuery.toCacheEntry] using h

private theorem sum_length_le_of_mem_support_answer [Nonempty B] (q : Query B B)
    (st : B → Cache B) (x : B × (B → Cache B)) (hx : x ∈ (IdealCipher.answer q st).support) :
    ∑ k, (x.2 k).length ≤ (∑ k, (st k).length) + 1 := by
  rcases x with ⟨a, st'⟩
  supp_cases hx [IdealCipher.answer] with ⟨⟨b, c⟩, hbc, rfl, rfl⟩
  refine IdealCipher.sum_length_update_le ?_
  rcases RandomPermutation.mem_support_answer hbc with ⟨-, hc⟩ | ⟨-, hc⟩ <;>
    dsimp only at hc <;> simp [hc]

private theorem toOuterMeasure_dmHits_answer_le [AddCommGroup B] (σ : B) (q : Query B B)
    (st : B → Cache B) (hst : ¬DMHits σ st) {Q : ℕ} (hsz : (st q.1).length ≤ Q) :
    (IdealCipher.answer q st).toOuterMeasure {x | DMHits σ x.2} ≤
      ((Fintype.card B - Q : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  have : Nonempty B := ⟨0⟩
  obtain ⟨k, pq⟩ := q
  dsimp only at hsz
  have hcard : Fintype.card B - (st k).length ≤ (freshAnswers (st k) pq).card :=
    card_freshAnswers_ge (st k) pq
  simp only [IdealCipher.answer, PMF.toOuterMeasure_map_apply]
  cases h : cachedAnswer (st k) pq with
  | some a =>
    rw [RandomPermutation.answer_of_cachedAnswer_eq_some h, PMF.toOuterMeasure_pure_apply]
    simp [hst]
  | none =>
    by_cases hne : (freshAnswers (st k) pq).Nonempty
    · rw [answer_of_cachedAnswer_eq_none h hne, PMF.toOuterMeasure_map_apply,
        Probability.PMF.toOuterMeasure_uniformOfFinset]
      calc _ ≤ (1 : ℝ≥0∞) * ((freshAnswers (st k) pq).card : ℝ≥0∞)⁻¹ := by
            gcongr
            norm_cast
            refine Finset.card_le_one.mpr fun a ha b hb => ?_
            simp only [Finset.mem_filter, Set.mem_preimage, Set.mem_ofPred_eq] at ha hb
            refine digest_toCacheEntry_injective pq ?_
            exact ((dmHits_update ha.2).resolve_left hst).trans
              ((dmHits_update hb.2).resolve_left hst).symm
        _ ≤ _ := by
            rw [one_mul]
            gcongr
            omega
    · have h0 : Fintype.card B - Q = 0 := by
        rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty] at hcard
        omega
      simp [h0]

omit [Fintype B] [DecidableEq B] in
/-- A size-guarded union bound: if, from a good state of size below `M`, each call turns bad with
probability at most `ε`, and each call grows the size by at most `1`, then a program making at
most `n` calls from a good state of size at most `M - n` ends bad with probability at most
`n · ε`. -/
private theorem toOuterMeasure_bad_le_of_size {ι S α : Type} {spec : ι → Type}
    {handler : (q : ι) → StateT S PMF (spec q)} {bad : S → Prop} (size : S → ℕ) (M : ℕ)
    (ε : ℝ≥0∞)
    (hstep : ∀ q s, ¬bad s → size s < M → (handler q s).toOuterMeasure {x | bad x.2} ≤ ε)
    (hgrow : ∀ q s, ∀ x ∈ (handler q s).support, size x.2 ≤ size s + 1)
    {program : OracleComp spec α} {n : ℕ} (hn : IsQueryBounded program n) {s : S}
    (hs : ¬bad s) (hsz : size s + n ≤ M) :
    ((interpret handler program).run s).toOuterMeasure {x | bad x.2} ≤ n * ε := by
  induction hn generalizing s with
  | pure a n =>
    simp only [run_interpret_pure, Probability.PMF.monad_pure_eq_pure,
      PMF.toOuterMeasure_pure_apply, ite_eq_right (show (a, s) ∉ {x : α × S | bad x.2} from hs)]
    exact zero_le
  | liftBind q cont n _ ih =>
    simp only [interp_norm, Probability.PMF.monad_bind_eq_bind]
    calc _ ≤ (handler q s).toOuterMeasure {x | bad x.2} + n * ε :=
          Probability.PMF.toOuterMeasure_bind_le_add _ _ _ _ _ fun y hmem hy =>
            ih y.1 hy (by have := hgrow q s y hmem; omega)
      _ ≤ ε + n * ε := by
          gcongr
          exact hstep q s hs (by omega)
      _ = (n + 1 : ℕ) * ε := by
          push_cast
          ring

private theorem dmHits_of_mem_support [Add B] [Nonempty B] (σ : B)
    {C : OracleComp (Spec B B) (B × B)} {st₀ st : B → Cache B}
    (h : (true, st) ∈
      ((interpret IdealCipher.answer (dmPreimageProgram σ C)).run st₀).support) :
    DMHits σ st := by
  supp_cases h [dmPreimageProgram, interp_norm] with
    ⟨⟨p, stA⟩, -, ⟨y, st₁⟩, hy, hbool, rfl⟩
  supp_cases hy [IdealCipher.answer, StateT.run] with ⟨⟨b, c⟩, hbc, rfl, rfl⟩
  refine ⟨p.1, (p.2, b), ?_, of_decide_eq_true hbool.symm⟩
  simpa [PermQuery.toCacheEntry_forward] using
    RandomPermutation.toCacheEntry_mem_of_mem_support_answer hbc

/-- **Davies–Meyer preimage bound for a coin-fixed finder**: against uniformly random independent
permutations, a finder making at most `Q` queries, followed by the final forward query, hits the
target with probability at most `(Q + 1) / (|B| - Q)`. -/
private theorem dmPreimageProgram_le [AddCommGroup B] (σ : B) {C : OracleComp (Spec B B) (B × B)}
    {Q : ℕ} (hC : IsQueryBounded C Q) :
    ((PMF.pi (fun _ : B => PMF.uniformOfFintype (Equiv.Perm B))).bind fun E =>
      interpret (fun (q : Query B B) => PMF.pure (evalPerm (E q.1) q.2))
        (dmPreimageProgram σ C)) true ≤
      ((Q + 1 : ℕ) : ℝ≥0∞) * ((Fintype.card B - Q : ℕ) : ℝ≥0∞)⁻¹ := by
  have : Nonempty B := ⟨0⟩
  have hlazy := uniform_interpret_eq_lazy (Key := B) (Block := B) (dmPreimageProgram σ C)
  rw [Probability.PMF.monad_bind_eq_bind] at hlazy
  rw [hlazy]
  refine (Cslib.Probability.PMF.map_apply_le_toOuterMeasure _ Prod.fst true
      fun ⟨b, st⟩ hsupp hb =>
        dmHits_of_mem_support σ ((show b = true from hb) ▸ hsupp)).trans
    (toOuterMeasure_bad_le_of_size (handler := IdealCipher.answer) (bad := DMHits σ)
      (fun st : B → Cache B => ∑ k, (st k).length) (Q + 1) _
      (fun q st hst hsz => toOuterMeasure_dmHits_answer_le σ q st hst
        (by
          have := Finset.single_le_sum (fun k _ => Nat.zero_le ((st k).length))
            (Finset.mem_univ q.1)
          omega))
      sum_length_le_of_mem_support_answer (isQueryBounded_dmPreimageProgram σ hC)
      (not_dmHits_nil σ) (by simp))

private theorem div_sub_le_two_mul_div {Q N : ℕ} (h : 2 * (Q + 1) ≤ N) :
    ((Q + 1 : ℕ) : ℝ) * ((N - Q : ℕ) : ℝ)⁻¹ ≤ 2 * (Q + 1 : ℝ) / N := by
  have hQN : Q ≤ N := by omega
  rw [Nat.cast_sub hQN, ← div_eq_mul_inv, div_le_div_iff₀ (by norm_num; omega) (by norm_num; omega)]
  cast_nlinarith [h]

/-- **Group-1 fixed-target compression preimage resistance** ([BlackRogawayShrimpton2002],
Section 2, p. 8, and Section 6, Lemma 6.3, p. 12): for each of the 12 group-1 PGV schemes over
blocks of order `2` and every fixed target `σ`, a randomized adaptive adversary making at most `Q`
forward and inverse ideal-cipher queries outputs a preimage of `σ` with probability at most
`2 (Q + 1) / |B|` (counting the final evaluation query explicitly on top of `Q`). -/
theorem pgvGroup1_preimage_le [AddCommGroup B] (hB : ∀ x : B, x + x = 0) (v₀ σ : B)
    {s : PGVScheme} (hs : s ∈ pgvGroup1) {A : ProbOracleComp (Spec B B) (B × B)} {Q : ℕ}
    (hQ : A.IsQueryBounded Q) :
    Pr[pgvPreimageGame (pgvCompress v₀ s) σ A] ≤ 2 * (Q + 1 : ℝ) / Fintype.card B := by
  by_cases h2 : 2 * (Q + 1) ≤ Fintype.card B
  · rw [pgvPreimageGame_pgvCompress_eq hB v₀ σ hs, pgvPreimageGame_daviesMeyer_eq]
    obtain ⟨ω, -, hω⟩ := Probability.PMF.exists_bind_apply_le
      (ProbOracleComp.coinLaw (pgvToDMInverter v₀ s A)) _ true
    have hle := hω.trans (dmPreimageProgram_le σ (ProbOracleComp.isQueryBounded_fixCoins
      (isQueryBounded_pgvToDMInverter v₀ s hQ) ω))
    have hne : ((Fintype.card B - Q : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    ennreal_to_real at hle
    exact hle.trans (div_sub_le_two_mul_div h2)
  · refine (Probability.PMF.toReal_apply_le_one _ _).trans ?_
    have hN : 0 < Fintype.card B := Fintype.card_pos_iff.mpr ⟨0⟩
    rw [le_div_iff₀ (by exact_mod_cast hN), one_mul]
    exact_mod_cast (by omega : Fintype.card B ≤ 2 * (Q + 1))

/-- **Group-1 compression inversion resistance** ([BlackRogawayShrimpton2002], Section 6,
Lemma 6.3, p. 12, `Adv^inv`): against a uniformly random target `σ`, an adversary making at most
`Q` ideal-cipher queries for every target inverts a group-1 compression function with probability
at most `2 (Q + 1) / |B|` (counting the final evaluation query explicitly on top of `Q`). -/
theorem pgvGroup1_inversion_le [AddCommGroup B] (hB : ∀ x : B, x + x = 0) (v₀ : B)
    {s : PGVScheme} (hs : s ∈ pgvGroup1) {A : B → ProbOracleComp (Spec B B) (B × B)} {Q : ℕ}
    (hQ : ∀ σ, (A σ).IsQueryBounded Q) :
    Pr[pgvInversionGame (pgvCompress v₀ s) A] ≤ 2 * (Q + 1 : ℝ) / Fintype.card B := by
  obtain ⟨σ, -, hσ⟩ := Probability.PMF.exists_bind_apply_le
    (Cslib.Probability.PMF.uniformOfFintype B) (fun σ => pgvPreimageGame (pgvCompress v₀ s) σ (A σ))
    true
  exact (ENNReal.toReal_mono (PMF.apply_ne_top _ _) hσ).trans
    (pgvGroup1_preimage_le hB v₀ σ hs (hQ σ))

end Cslib.IdealCipher
