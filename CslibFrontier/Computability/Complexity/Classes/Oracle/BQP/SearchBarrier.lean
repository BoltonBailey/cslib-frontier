/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.BQP.Basic
public import CslibFrontier.Computability.Complexity.Classes.Oracle.BakerGillSolovay
import CslibFrontier.Computability.Complexity.Classes.Oracle.BQP.Counting
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Foundations.Quantum.Measurement.Overlap
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.Order.Chebyshev

/-!
# The Bennett–Bernstein–Brassard–Vazirani quantum search barrier (`NP^A ⊈ BQP^A`)

Bennett, Bernstein, Brassard and Vazirani [BBBV1997] proved that unstructured `N`-item search
requires `Ω(√N)` quantum queries, and consequently there exists an oracle `A` relative to which
`NP^A ⊈ BQP^A` (`Cslib.Complexity.exists_NPWithOracle_not_subset_BQPWithOracle`). Paired with the
`TQBF` collapse `BQP^TQBF = NP^TQBF` (`Cslib.Complexity.exists_BQPWithOracle_eq_NPWithOracle`), no
relativizing proof can resolve whether `NP ⊆ BQP` or `BQP = NP`
(`Cslib.Complexity.bbbv_relativization_barrier`).

**Proof outline.** For any base oracle `A₀ : Set (List Bool)`, inserting a single `n`-bit string
`y : Fin n → Bool` modifies `languageOracleTable` only on query registers whose `10*`-unframing
(`Cslib.Quantum.decodeQueryWord`) equals `some (List.ofFn y)`. Along the run of an `OracleCircuit`
with `T = codes.queryCount` oracle queries against `A₀`, each `.query` step moves the state for
`insert y A₀` away from the `A₀`-trajectory by at most `2` times the `L²` norm on the
`y`-querying basis subspace, while ordinary unitary gates preserve `L²` distance identically.
Summing squared distances over all `y ∈ {0, 1}^n` via Cauchy–Schwarz and disjointness of the
`y`-fibers gives

`∑_{y ∈ {0,1}^n} ‖ψ_y - ψ_∅‖² ≤ 4 T²`

and hence, via `abs_measureProb_sub_le_norm_sub`, `∑_{y ∈ {0,1}^n} (p_y - p_∅)² ≤ 4 T²`. When `A₀`
has no words of length `n` and `144 T² < 2^n`, either `p_∅ ≥ 1/2` (planting nothing defeats
soundness on `1^n ∉ unaryLengthLanguage A`) or some `y` satisfies `p_y < 2/3` (planting
`{List.ofFn y}` defeats completeness on `1^n ∈ unaryLengthLanguage A`). Spacing stage lengths `n_k`
past every earlier circuit's `queryWidth` diagonalizes against all uniform quantum oracle circuit
families simultaneously.

**Source mapping and model.** Bennett, Bernstein, Brassard and Vazirani [BBBV1997] formulate query
magnitude, the hybrid perturbation bound, the summed `L²` bound, and the oracle separation of `NP`
from bounded-query quantum time for oracle quantum Turing machines. Here we prove the deterministic
stage diagonalization `∃ A, NP^A ⊈ BQP^A` directly on the uniform fixed-gate oracle circuit model
`Cslib.Complexity.BQPWithOracle` with `10*`-delimited bit-queries, and combine it with the `TQBF`
collapse ([Baker, Gill and Solovay][BakerGillSolovay1975]; [Arora and Barak][AroraBarak09]).

## Main results

* `Cslib.Quantum.sum_sq_languageAcceptProb_plant_sub_le`: the BBBV `L²` query-magnitude sum bound
  `∑_y (p_y - p_∅)² ≤ 4 * queryCount²` for `UniformOracleCircuitFamily`.
* `Cslib.Complexity.exists_unaryLengthLanguage_notMem_BQPWithOracle`: some oracle's unary length
  language lies outside `BQP` relative to it.
* `Cslib.Complexity.exists_NPWithOracle_not_subset_BQPWithOracle`: `∃ A, NP^A ⊈ BQP^A`.
* `Cslib.Complexity.bbbv_relativization_barrier`: two-sided relativization barrier for `NP` vs
  `BQP`.

## References

* [C. H. Bennett, E. Bernstein, G. Brassard, U. Vazirani, *Strengths and Weaknesses of Quantum
  Computing*][BBBV1997]
* [T. Baker, J. Gill, R. Solovay, *Relativizations of the P =? NP Question*][BakerGillSolovay1975]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

public section

namespace Cslib.Quantum

open Finset

/-! ### Pure-state `L²` hybrid disturbance bound on `OracleCircuit` -/

/-- Basis states of `m` qubits whose prefix of `a` query wires decodes to `List.ofFn y`. -/
private noncomputable def queryHitSet {a b m n : ℕ} (hq : a + b ≤ m) (y : Fin n → Bool) :
    Finset (Fin m → Bool) :=
  univ.filter fun z =>
    decodeQueryWord (List.ofFn (queryRegisters (Fin.castLEEmb hq) z).1) = some (List.ofFn y)

private theorem sum_measureProb_queryHitSet_le {a b m n : ℕ} (hq : a + b ≤ m) (φ : Qubits m) :
    ∑ y : Fin n → Bool, measureProb φ (queryHitSet hq y) ≤ ‖φ‖ ^ 2 := by
  unfold measureProb
  rw [← Finset.sum_biUnion (fun y₁ _ y₂ _ hne => Finset.disjoint_left.mpr fun z h₁ h₂ =>
    hne (List.ofFn_injective (Option.some.inj
      ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)))),
    ← measureProb, ← measureProb_univ]
  exact measureProb_le_measureProb_univ φ _

private theorem norm_xorQuery_plant_sub_le {a b m n : ℕ} (hq : a + b ≤ m)
    (A₀ : Set (List Bool)) (y : Fin n → Bool) (φ : Qubits m) :
    ‖(xorQuery (languageOracleTable (insert (List.ofFn y) A₀) a b) (Fin.castLEEmb hq)).eval φ -
        (xorQuery (languageOracleTable A₀ a b) (Fin.castLEEmb hq)).eval φ‖ ≤
      2 * Real.sqrt (measureProb φ (queryHitSet hq y)) := by
  classical
  set G := languageOracleTable (insert (List.ofFn y) A₀) a b
  set H := languageOracleTable A₀ a b
  set S := queryHitSet hq y
  let ψ : Qubits m := WithLp.toLp 2 fun z => if z ∈ S then φ.ofLp z else 0
  have hψ : ‖ψ‖ = Real.sqrt (measureProb φ S) := by
    rw [EuclideanSpace.norm_eq, measureProb]
    simp [ψ, apply_ite]
  have heq : (xorQuery G (Fin.castLEEmb hq)).eval φ - (xorQuery H (Fin.castLEEmb hq)).eval φ =
      (xorQuery G (Fin.castLEEmb hq)).eval ψ - (xorQuery H (Fin.castLEEmb hq)).eval ψ := by
    ext z
    obtain ⟨⟨q, r, w⟩, rfl⟩ := (queryRegisters (Fin.castLEEmb hq)).symm.surjective z
    simp only [WithLp.ofLp_sub, Pi.sub_apply, xorQuery_eval_apply, ψ, S, queryHitSet, mem_filter,
      mem_univ, true_and, Equiv.apply_symm_apply]
    split_ifs with hdec
    · rfl
    · have hGH : G q = H q := funext fun i => by
        simp only [G, H, languageOracleTable, languageOracleBit]
        cases hq' : decodeQueryWord (List.ofFn q) with
        | none => rfl
        | some v => simp [Set.mem_insert_iff, show v ≠ List.ofFn y from fun h => hdec (h ▸ hq')]
      simp [hGH]
  rw [heq]
  simpa [hψ, two_mul] using
    norm_sub_le ((xorQuery G (Fin.castLEEmb hq)).eval ψ) ((xorQuery H (Fin.castLEEmb hq)).eval ψ)

/-- Pre-query states visited along `OracleCircuit.toCircuit m H codes` starting from `ψ`. -/
private noncomputable def preQueryStates {a b m : ℕ} (hq : a + b ≤ m)
    (H : (Fin a → Bool) → Fin b → Bool) : OracleCircuit → Qubits m → List (Qubits m)
  | [], _ => []
  | .gate c :: rest, ψ =>
    preQueryStates hq H rest ((c.toPlacedGate? m).elim ψ fun pg => pg.eval ψ)
  | .query :: rest, ψ =>
    ψ :: preQueryStates hq H rest ((xorQuery H (Fin.castLEEmb hq)).eval ψ)

private theorem length_preQueryStates {a b m : ℕ} (hq : a + b ≤ m)
    (H : (Fin a → Bool) → Fin b → Bool) (codes : OracleCircuit) (ψ : Qubits m) :
    (preQueryStates hq H codes ψ).length = codes.queryCount := by
  induction codes generalizing ψ with
  | nil => rfl
  | cons inst rest ih =>
    cases inst <;> simp [preQueryStates, OracleCircuit.queryCount, OracleGateCode.isQuery,
      List.countP_cons, ih]

private theorem norm_mem_preQueryStates {a b m : ℕ} (hq : a + b ≤ m)
    (H : (Fin a → Bool) → Fin b → Bool) (codes : OracleCircuit) {ψ : Qubits m}
    (hψ : ‖ψ‖ = 1) : ∀ φ ∈ preQueryStates hq H codes ψ, ‖φ‖ = 1 := by
  induction codes generalizing ψ with
  | nil => simp [preQueryStates]
  | cons inst rest ih =>
    cases inst with
    | gate c =>
      simp only [preQueryStates]
      cases c.toPlacedGate? m <;> exact ih (by simpa using hψ)
    | query =>
      simp only [preQueryStates, List.mem_cons, forall_eq_or_imp]
      exact ⟨hψ, ih (by simpa using hψ)⟩

private theorem norm_eval_toCircuit_plant_sub_le {a b m n : ℕ} (hq : a + b ≤ m)
    (A₀ : Set (List Bool)) (y : Fin n → Bool)
    (codes : OracleCircuit) (ψ₁ ψ₂ : Qubits m) :
    ‖Circuit.eval
        (OracleCircuit.toCircuit m (languageOracleTable (insert (List.ofFn y) A₀) a b) codes) ψ₁ -
      Circuit.eval (OracleCircuit.toCircuit m (languageOracleTable A₀ a b) codes) ψ₂‖ ≤
      ‖ψ₁ - ψ₂‖ +
        2 * ((preQueryStates hq (languageOracleTable A₀ a b) codes ψ₂).map
          fun φ => Real.sqrt (measureProb φ (queryHitSet hq y))).sum := by
  induction codes generalizing ψ₁ ψ₂ with
  | nil => simp [OracleCircuit.toCircuit, preQueryStates]
  | cons inst rest ih =>
    cases inst with
    | gate c =>
      simp only [OracleCircuit.toCircuit, List.filterMap_cons, OracleGateCode.toPlacedGate?,
        preQueryStates]
      cases c.toPlacedGate? m with
      | none => exact ih ψ₁ ψ₂
      | some pg =>
        simpa only [OracleCircuit.toCircuit, Option.elim_some, Circuit.eval_cons, ← map_sub,
          LinearIsometryEquiv.norm_map] using ih (pg.eval ψ₁) (pg.eval ψ₂)
    | query =>
      set U₁ := (xorQuery (languageOracleTable (insert (List.ofFn y) A₀) a b)
        (Fin.castLEEmb hq)).eval
      set U₂ := (xorQuery (languageOracleTable A₀ a b) (Fin.castLEEmb hq)).eval
      simp only [OracleCircuit.toCircuit, List.filterMap_cons, OracleGateCode.toPlacedGate?,
        preQueryStates, hq, ↓reduceDIte, Circuit.eval_cons, List.map_cons, List.sum_cons, mul_add]
      have hstep := ih (U₁ ψ₁) (U₂ ψ₂)
      simp only [OracleCircuit.toCircuit] at hstep
      have htri := norm_sub_le_norm_sub_add_norm_sub (U₁ ψ₁) (U₁ ψ₂) (U₂ ψ₂)
      rw [← map_sub, LinearIsometryEquiv.norm_map] at htri
      linarith [norm_xorQuery_plant_sub_le hq A₀ y ψ₂]

/-- **BBBV `L²` acceptance-probability hybrid bound** [Bennett, Bernstein, Brassard and
Vazirani][BBBV1997]: for every base oracle `A₀`, inserting a single `n`-bit string `y` changes
`F.languageAcceptProb` on `x` by `(p_y - p_∅)` satisfying
`∑_{y ∈ {0,1}^n} (p_y - p_∅)² ≤ 4 · queryCount²`, depending strictly on the number of oracle
queries (independent of non-query unitary gate count). -/
theorem sum_sq_languageAcceptProb_plant_sub_le (F : UniformOracleCircuitFamily)
    (A₀ : Set (List Bool)) (n : ℕ) (x : List Bool) :
    ∑ y : Fin n → Bool,
        (F.languageAcceptProb (insert (List.ofFn y) A₀) x - F.languageAcceptProb A₀ x) ^ 2 ≤
      4 * ((F.description 0 x.length).instructions.queryCount : ℝ) ^ 2 := by
  set D := F.description 0 x.length
  set T := D.instructions.queryCount
  have hq : D.queryWidth + D.responseWidth ≤ D.width := (F.wellFormed 0 x.length).query_le
  set states := preQueryStates hq (languageOracleTable A₀ D.queryWidth D.responseWidth)
    D.instructions (ket (inputState D.width (false :: x)))
  have hlen : states.length = T := length_preQueryStates hq _ _ _
  have hunit (i : Fin states.length) : ‖states[i.val]‖ = 1 :=
    norm_mem_preQueryStates hq _ _ (norm_ket _) _ (List.getElem_mem i.isLt)
  have hterm (y : Fin n → Bool) :
      (F.languageAcceptProb (insert (List.ofFn y) A₀) x - F.languageAcceptProb A₀ x) ^ 2 ≤
        4 * (T : ℝ) * ∑ i : Fin states.length, measureProb states[i.val] (queryHitSet hq y) := by
    have hn := norm_eval_toCircuit_plant_sub_le hq A₀ y D.instructions
      (ket (inputState D.width (false :: x))) (ket (inputState D.width (false :: x)))
    change _ ≤ _ + 2 * (states.map _).sum at hn
    rw [sub_self, norm_zero, zero_add, ← F.languageRun_eq, ← F.languageRun_eq,
      ← List.ofFn_getElem (xs := states), List.map_ofFn, List.sum_ofFn] at hn
    dsimp only [Function.comp_apply] at hn
    have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin states.length)))
      (f := fun i => Real.sqrt (measureProb states[i.val] (queryHitSet hq y)))
    simp only [Finset.card_univ, Fintype.card_fin, hlen,
      Real.sq_sqrt (measureProb_nonneg _ _)] at hcs
    have hsq := pow_le_pow_left₀ (abs_nonneg _)
      ((abs_measureProb_sub_le_norm_sub (F.norm_languageRun (insert (List.ofFn y) A₀) x)
        (F.norm_languageRun A₀ x) (accepting D.width)).trans hn) 2
    rw [sq_abs, ← F.languageAcceptProb_eq, ← F.languageAcceptProb_eq] at hsq
    nlinarith
  calc
    ∑ y : Fin n → Bool,
        (F.languageAcceptProb (insert (List.ofFn y) A₀) x - F.languageAcceptProb A₀ x) ^ 2
      ≤ ∑ y, 4 * (T : ℝ) * ∑ i : Fin states.length, measureProb states[i.val] (queryHitSet hq y) :=
          Finset.sum_le_sum fun y _ => hterm y
    _ = 4 * (T : ℝ) *
          ∑ i : Fin states.length, ∑ y, measureProb states[i.val] (queryHitSet hq y) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ 4 * (T : ℝ) * ∑ _i : Fin states.length, (1 : ℝ) := by
          gcongr with i
          simpa [hunit i] using sum_measureProb_queryHitSet_le (n := n) hq states[i.val]
    _ = 4 * (T : ℝ) ^ 2 := by simp [hlen]; ring

/-- Changing an oracle only on words of length `≥ queryWidth` leaves `languageAcceptProb`
unchanged, because every `10*`-decoded query word has length strictly below `queryWidth`. -/
private theorem UniformOracleCircuitFamily.languageAcceptProb_congr_lt_queryWidth
    (F : UniformOracleCircuitFamily) {A B : Set (List Bool)} (x : List Bool)
    (hag : ∀ w, w.length < (F.description 0 x.length).queryWidth → (w ∈ A ↔ w ∈ B)) :
    F.languageAcceptProb A x = F.languageAcceptProb B x := by
  rw [F.languageAcceptProb_eq, F.languageAcceptProb_eq, F.languageRun_eq, F.languageRun_eq]
  congr 4
  funext q i
  simp only [languageOracleTable, languageOracleBit]
  cases hdec : decodeQueryWord (List.ofFn q) with
  | none => rfl
  | some w =>
    simp only [Option.elim_some]
    rw [decide_eq_decide.mpr (hag w (by simpa using length_lt_of_decodeQueryWord_eq_some hdec))]

end Cslib.Quantum

namespace Cslib.Complexity

open Finset Filter Quantum _root_.Turing.MultiTapeTM

/-! ### Stagewise BBBV oracle construction -/

/-- Single-stage defeat: once `144 * queryCount² < 2^n` and `A₀` has no words of length `n`,
there is a subset `S ⊆ {w | w.length = n}` such that `F` fails to decide `unaryLengthLanguage` on
`1^n` relative to `A₀ ∪ S`. -/
private theorem exists_stage_defeat_bqp (F : UniformOracleCircuitFamily)
    {A₀ : Set (List Bool)} {n : ℕ} (hA₀ : ∀ w ∈ A₀, w.length ≠ n)
    (hgap : 144 * ((F.description 0 n).instructions.queryCount) ^ 2 < 2 ^ n) :
    ∃ S : Set (List Bool), (∀ w ∈ S, w.length = n) ∧
      ¬(((List.replicate n true ∈ unaryLengthLanguage (A₀ ∪ S) →
            2 / 3 ≤ F.languageAcceptProb (A₀ ∪ S) (List.replicate n true)) ∧
          (List.replicate n true ∉ unaryLengthLanguage (A₀ ∪ S) →
            F.languageAcceptProb (A₀ ∪ S) (List.replicate n true) ≤ 1 / 3))) := by
  classical
  set u := List.replicate n true
  by_cases hp0 : 1 / 2 ≤ F.languageAcceptProb A₀ u
  · refine ⟨∅, by simp, fun ⟨_, hno⟩ => ?_⟩
    rw [Set.union_empty] at hno
    linarith [hno (by
      simpa only [u, replicate_mem_unaryLengthLanguage, not_exists, not_and] using hA₀)]
  · push Not at hp0
    suffices ∃ y : Fin n → Bool, F.languageAcceptProb (insert (List.ofFn y) A₀) u < 2 / 3 by
      obtain ⟨y, hy⟩ := this
      refine ⟨{List.ofFn y}, by simp, fun ⟨hyes, _⟩ => ?_⟩
      rw [Set.union_singleton] at hyes
      linarith [hyes (replicate_mem_unaryLengthLanguage.mpr
        ⟨List.ofFn y, Set.mem_insert _ _, List.length_ofFn⟩)]
    by_contra! hall
    have hsum := sum_sq_languageAcceptProb_plant_sub_le F A₀ n u
    rw [List.length_replicate] at hsum
    have hlow : (2 : ℝ) ^ n / 36 ≤ ∑ y : Fin n → Bool,
        (F.languageAcceptProb (insert (List.ofFn y) A₀) u - F.languageAcceptProb A₀ u) ^ 2 := by
      simpa [div_eq_mul_inv] using
        Finset.sum_le_sum (s := (univ : Finset (Fin n → Bool))) fun y _ =>
          (by have := hall y; nlinarith : (1 / 36 : ℝ) ≤
            (F.languageAcceptProb (insert (List.ofFn y) A₀) u - F.languageAcceptProb A₀ u) ^ 2)
    cast_linarith

private theorem eventually_144_mul_queryCount_sq_lt_two_pow (F : UniformOracleCircuitFamily) :
    ∀ᶠ n in atTop, 144 * ((F.description 0 n).instructions.queryCount) ^ 2 < 2 ^ n := by
  obtain ⟨c, d, hbound⟩ := F.exists_resource_bound
  refine (PolynomiallyBounded.eventually_lt_two_pow
    (by fun_prop : PolynomiallyBounded fun n => 144 * (c * (n + 2) ^ d) ^ 2)).mono fun n hn => ?_
  have hq : (F.description 0 n).instructions.queryCount ≤ c * (n + 2) ^ d :=
    List.countP_le_length.trans <| (Nat.le_add_left _ _).trans <|
      (F.description 0 n).width_add_length_le_encoding_length.trans (by simpa using hbound 0 n)
  exact (Nat.mul_le_mul_left 144 (Nat.pow_le_pow_left hq 2)).trans_lt hn

/-- **Bennett–Bernstein–Brassard–Vazirani (1997)** [BBBV1997]: there exists an oracle language `A`
whose unary length language is not in `BQP` relative to `A`. -/
theorem exists_unaryLengthLanguage_notMem_BQPWithOracle :
    ∃ A : Set (List Bool), unaryLengthLanguage A ∉ BQPWithOracle A encBits := by
  classical
  let oracleOf (b : ℕ → Set (List Bool)) : Set (List Bool) := {w | w ∈ b w.length}
  obtain ⟨b, hb⟩ := exists_forall_of_blocks (ι := UniformOracleCircuitFamily)
    (Block := fun _ => Set (List Bool)) (fun _ => ∅)
    (fun F c => ∃ n, ¬((List.replicate n true ∈ unaryLengthLanguage (oracleOf c) →
        2 / 3 ≤ F.languageAcceptProb (oracleOf c) (List.replicate n true)) ∧
      (List.replicate n true ∉ unaryLengthLanguage (oracleOf c) →
        F.languageAcceptProb (oracleOf c) (List.replicate n true) ≤ 1 / 3)))
    fun F b m hbm => by
      obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_144_mul_queryCount_sq_lt_two_pow F)
      set n := max m N + 1
      have hbn : b n = ∅ := hbm n (by omega)
      obtain ⟨S, hSlen, hdefeat⟩ := exists_stage_defeat_bqp F (A₀ := oracleOf b)
        (fun w hw hl => by change w ∈ b w.length at hw; rwa [hl, hbn] at hw) (hN n (by omega))
      have hupd : oracleOf (Function.update b n S) = oracleOf b ∪ S := Set.ext fun w => by
        by_cases hl : w.length = n
        · simp [oracleOf, hl, hbn]
        · simp [oracleOf, hl, show w ∉ S from fun hw => hl (hSlen w hw)]
      refine ⟨max n (F.description 0 n).queryWidth, Function.update b n S,
        fun k hk => (Function.update_of_ne (by omega) _ _).trans (hbm k (by omega)),
        fun k hk => Function.update_of_ne (by omega) _ _,
        fun c hc => ⟨n, fun hspec => ?_⟩⟩
      have hag (w : List Bool) (hw : w.length ≤ max n (F.description 0 n).queryWidth) :
          w ∈ oracleOf c ↔ w ∈ oracleOf b ∪ S :=
        hupd ▸ (congrArg (w ∈ ·) (hc w.length hw)).to_iff
      have hmem : List.replicate n true ∈ unaryLengthLanguage (oracleOf c) ↔
          List.replicate n true ∈ unaryLengthLanguage (oracleOf b ∪ S) := by
        simp only [replicate_mem_unaryLengthLanguage]
        exact exists_congr fun w => and_congr_left fun hl => hag w (by omega)
      exact hdefeat (by
        rwa [← hmem, ← F.languageAcceptProb_congr_lt_queryWidth _ fun w hw =>
          hag w (by simp at hw; omega)])
  exact ⟨oracleOf b, fun h => (mem_BQPWithOracle.mp h).elim fun F hF =>
    (hb F).elim fun n hn => hn (hF (List.replicate n true))⟩

/-- **Bennett–Bernstein–Brassard–Vazirani (1997)** [BBBV1997]: there exists an oracle language `A`
relative to which `NP ⊈ BQP`. -/
theorem exists_NPWithOracle_not_subset_BQPWithOracle :
    ∃ A : Set (List Bool), ¬NPWithOracle A encBits ⊆ BQPWithOracle A encBits := by
  obtain ⟨A, hA⟩ := exists_unaryLengthLanguage_notMem_BQPWithOracle
  exact ⟨A, fun hsub => hA (hsub (unaryLengthLanguage_mem_NPWithOracle A))⟩

/-- **The quantum search relativization barrier** [Baker, Gill and Solovay][BakerGillSolovay1975],
[Bennett, Bernstein, Brassard and Vazirani][BBBV1997]: there is an oracle relative to which
`BQP = NP`, and another relative to which `NP ⊈ BQP`. -/
theorem bbbv_relativization_barrier :
    (∃ A : Set (List Bool), BQPWithOracle A encBits = NPWithOracle A encBits) ∧
      ∃ B : Set (List Bool), ¬NPWithOracle B encBits ⊆ BQPWithOracle B encBits :=
  ⟨exists_BQPWithOracle_eq_NPWithOracle, exists_NPWithOracle_not_subset_BQPWithOracle⟩

end Cslib.Complexity
