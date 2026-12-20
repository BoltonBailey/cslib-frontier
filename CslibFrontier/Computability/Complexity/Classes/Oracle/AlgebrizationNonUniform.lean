/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Oracle.Selection
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Exponential
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Extension
import CslibFrontier.Computability.Complexity.Classes.Oracle.Algebrization
import CslibFrontier.Computability.Complexity.Classes.Oracle.AlgebrizationCollapse
import CslibFrontier.Computability.Complexity.Classes.Oracle.ClockedMachine
import CslibFrontier.Computability.Complexity.Classes.Oracle.PPoly
import CslibFrontier.Foundations.BooleanAnalysis.MultiquadraticExtension
import Mathlib.Algebra.MonoidAlgebra.Cardinal

/-!
# Non-uniform algebrization barriers (`NP^{Ã} ⊆ P^A/poly` and `NEXP^{Ã} ⊆ P^A/poly`)

This module combines oracle-circuit simulation (`Cslib.Complexity.PWithOracle_subset_PPolyOracle`)
with extension-oracle constructions to prove two non-uniform algebrization barriers from
[Aaronson and Wigderson][AaronsonWigderson2009]:

* `Cslib.Complexity.exists_NPWithOracle_extension_subset_PPolyOracle`: immediate `P/poly` corollary
  of Theorem 5.1 (Section 5.1, p. 23), giving an oracle `A` and multilinear extension `E` with
  `NP^{Ã} ⊆ P^A/poly ⊆ P^{Ã}/poly`.
* `Cslib.Complexity.exists_NEXPWithOracle_extension_subset_PPolyOracle` (and its single-query-layer
  circuit witness `Cslib.Complexity.exists_NEXPWithOracle_extension_singleQuery_circuits`): the
  polynomial-size `NEXP^{Ã} ⊆ P^A/poly` consequence on p. 27 following Theorem 5.6 (Section 5.3,
  pp. 26–27; cf. [Wilson][Wilson1985] for the relativized `EXP^{NP^A} ⊂ P^A/poly` precursor cited
  there). The sharper linear-size `NTIME^{Ã}(2^n) ⊂ SIZE^A(n)` statement of Theorem 5.6 (p. 26)
  itself is not formalized here; our single-query-layer circuit witness uses polynomially bounded
  query arity (`PolynomiallyBounded s`).

## Proof overview for `NEXP^{Ã} ⊆ P^A/poly`

1. We maintain automorphism-invariant multiquadratic extensions (`ExtensionOracle.AutInvariant`), so
   `E.language ν` is independent of the field naming `ν`
   (`ExtensionOracle.language_eq_of_autInvariant`), and fixing one `ν₀ : FieldNaming` suffices for
   all namings simultaneously.
2. Each verifier candidate `(M, p) : ClockedOracleMachine × Polynomial ℕ` and input length `n` is
   scheduled at the polynomially bounded stage `stageOf enum idx n`, where `M.clock` on `(x, w)` is
   at most `2 ^ stageOf`.
3. In each stage `M`, we fold over all `≤ (M + 1) ^ 2 * 2 ^ M` task-input pairs at stage `M`,
   locking the `≤ 2 ^ M` query words (each of length `≤ 2 ^ M`) of an accepting admissible extension
   whenever one exists, keeping arities `< codeArity M = (7 * M + 10) + M` frozen. Across stages
   `0..M`, the locked word set has cardinality `≤ lockedCardBudget (M + 1)` with every word of
   length `≤ 2 ^ M`, so `exists_query_points` gives Galois-closed point sets of total size
   `≤ lockedCardBudget (M + 1) * 2 ^ M ≤ 2 ^ (6 * M + 3)`.
4. Lemma 4.5 (`Cslib.BitString.exists_card_le_forall_exists_mem_restrictDegree_two`) at arity
   `codeArity M` yields a bad cube subset `Bad` of size `≤ 2 ^ (6 * M + 3)`, leaving more than
   `(M + 1) ^ 2` clean `2 ^ M`-word blocks `{z ++ u | u ∈ {0, 1}^M}` disjoint from `Bad`. Assigning
   a distinct clean prefix `z` to each stage-`M` task writes its locked truth table at
   `z ++ padBitsToM x` and averages the patched polynomials over the Galois group via
   `exists_forall_map_eq_self` to preserve automorphism invariance and every locked evaluation.
5. In the inverse limit `(A_inf, E_inf)`, a 3-gate single-query-layer circuit
   `(queryLayer src).comp (constLayer n)` of fan-in `max (codeArity M) 2 = poly(n)` reads
   `L.slice n` from `A_inf` in one query.

## Main results

* `Cslib.Complexity.ExtensionOracle.PPolyOracle_subset_language`:
  `PPolyOracle A ⊆ PPolyOracle (E.language ν)`.
* `Cslib.Complexity.ExtensionOracle.NEXPWithOracle_subset_language`:
  `NEXPWithOracle A enc ⊆ NEXPWithOracle (E.language ν) enc`.
* `Cslib.Complexity.exists_NPWithOracle_extension_subset_PPolyOracle`: `P/poly` corollary of
  Theorem 5.1 (`NP^{Ã} ⊆ P^A/poly`).
* `Cslib.Complexity.exists_NEXPWithOracle_extension_singleQuery_circuits`,
  `Cslib.Complexity.exists_NEXPWithOracle_extension_subset_PPolyOracle`: `NEXP^{Ã} ⊆ P^A/poly`
  consequence on p. 27 following Theorem 5.6 (Section 5.3, pp. 26–27).

## References

* [S. Aaronson, A. Wigderson, *Algebrization: A New Barrier in Complexity
  Theory*][AaronsonWigderson2009]
* [C. B. Wilson, *Relativized circuit complexity*][Wilson1985]
-/

public section

namespace Cslib.Complexity

open BitString Circuits Circuits.Boolean Probability _root_.Turing _root_.Turing.MultiTapeTM
  MvPolynomial

/-- Every language in `P/poly` relative to `A` is in `P/poly` relative to the language of any
extension oracle `E` of `A`, under every naming of the finite fields. -/
theorem ExtensionOracle.PPolyOracle_subset_language {A : Language Bool} {d : ℕ}
    (E : ExtensionOracle A d) (ν : FieldNaming) :
    PPolyOracle A ⊆ PPolyOracle (E.language ν) :=
  PPolyOracle_subset_PPolyOracle_of_mem
    (PWithOracle_subset_PPolyOracle (E.language ν) A
      ((E.polyTimeReducible_language ν).mem_PWithOracle (mem_PWithOracle_self _)))

/-- For any extension oracle `E` of `A` and naming `ν` of the finite fields,
`NEXPWithOracle A enc ⊆ NEXPWithOracle (E.language ν) enc`. -/
theorem ExtensionOracle.NEXPWithOracle_subset_language {α : Type} {A : Set (List Bool)} {d : ℕ}
    (E : ExtensionOracle A d) (ν : FieldNaming) (enc : α ↪ List Bool) :
    NEXPWithOracle A enc ⊆ NEXPWithOracle (E.language ν) enc :=
  NEXPWithOracle_subset_of_mem_PWithOracle
    ((E.polyTimeReducible_language ν).mem_PWithOracle (mem_PWithOracle_self _)) enc

/-- **Non-uniform `NP` collapse via `TQBF` (`NP ⊄ P/poly` fails to algebrize)**
(immediate `P/poly` corollary of [Aaronson and Wigderson][AaronsonWigderson2009], Theorem 5.1
(Section 5.1, p. 23), via `PWithOracle_subset_PPolyOracle`): there are an oracle language `A` and
an extension oracle `E` of `A`, of degree at most one in each variable, such that under every
naming of the finite fields every language in `NPWithOracle (E.language ν) encBits` lies in
`PPolyOracle A` (and hence in `PPolyOracle (E.language ν)`). -/
theorem exists_NPWithOracle_extension_subset_PPolyOracle :
    ∃ (A : Language Bool) (E : ExtensionOracle A 1), ∀ ν : FieldNaming,
      ∀ L : Language Bool,
        (L : Set (List Bool)) ∈ NPWithOracle (E.language ν) encBits →
          L ∈ PPolyOracle A ∧ L ∈ PPolyOracle (E.language ν) := by
  obtain ⟨A, E, h⟩ := exists_NPWithOracle_extension_subset_PWithOracle
  exact ⟨A, E, fun ν L hL => ⟨PWithOracle_subset_PPolyOracle A L (h ν hL),
    E.PPolyOracle_subset_language ν (PWithOracle_subset_PPolyOracle A L (h ν hL))⟩⟩

/-! ### `NEXP^{Ã} ⊆ P^A/poly` witness-locking and multiquadratic coding construction -/

section NonUniformNEXPCollapse

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

private abbrev FieldOrder : Type := Nat.Primes × ℕ+

private abbrev mkFieldOrder (p : ℕ) [Fact p.Prime] (k : ℕ) [NeZero k] : FieldOrder :=
  ((⟨p, Fact.out⟩ : Nat.Primes), (⟨k, NeZero.pos k⟩ : ℕ+))

/-- Verifier candidate `(M, p)`: a clocked deterministic oracle machine and witness-exponent
polynomial. -/
private abbrev NEXPCand : Type := ClockedOracleMachine × Polynomial ℕ

/-- Stage assignment for candidate `idx` and input length `n`: polynomially bounded in `n` for each
fixed `idx`, while bounding `idx`, `n`, and `log₂` of the verifier clock on `(x, w)`. -/
private def stageOf (enum : ℕ → NEXPCand) (idx n : ℕ) : ℕ :=
  let (M, p) := enum idx
  idx + n + M.clockCoeff + M.clockDegree * (n + p.eval n + 3)

private theorem clock_le_two_pow_stageOf (enum : ℕ → NEXPCand) (idx : ℕ)
    (x w : List Bool) (hw : w.length = 2 ^ (enum idx).2.eval x.length) :
    (enum idx).1.clock (encProd encBits encBits (x, w)).length ≤ 2 ^ stageOf enum idx x.length := by
  rcases h : enum idx with ⟨M, p⟩
  simp only [h, ClockedOracleMachine.clock, stageOf, length_encProd, encBits_apply, hw]
  set n := x.length
  have hbase : 2 * n + 1 + 2 ^ p.eval n + 1 ≤ 2 ^ (n + p.eval n + 3) := by
    linarith [Nat.lt_two_pow_self (n := n + 1),
      Nat.pow_le_pow_right two_pos (show n + 2 ≤ n + p.eval n + 2 by omega),
      Nat.pow_le_pow_right two_pos (show p.eval n ≤ n + p.eval n + 2 by omega),
      show 2 ^ (n + 2) = 2 * 2 ^ (n + 1) by ring,
      show 2 ^ (n + p.eval n + 3) = 2 * 2 ^ (n + p.eval n + 2) by ring]
  exact ((Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left hbase _)).trans_eq <| by
    rw [← pow_mul, mul_comm (n + p.eval n + 3), ← pow_add]).trans
    (Nat.pow_le_pow_right two_pos (by omega))

/-- Whether candidate `(M, p)` accepts `x` under oracle language `O`. -/
private def AcceptsCand (cand : NEXPCand) (O : Set (List Bool)) (x : List Bool) : Prop :=
  ∃ w : List Bool, w.length = 2 ^ cand.2.eval x.length ∧
    OracleComp.interpret (m := Id) (languageOracle O)
      (cand.1.accept (encProd encBits encBits (x, w))) = true

/-- Coding arity `8 * M + 10 = (7 * M + 10) + M` for stage `M`. -/
private abbrev codeArity (M : ℕ) : ℕ := (7 * M + 10) + M

/-- Cumulative upper bound on locked query-word count at the start of stage `M`. -/
private def lockedCardBudget : ℕ → ℕ
  | 0 => 0
  | M + 1 => lockedCardBudget M + (M + 1) ^ 2 * 2 ^ (2 * M)

private theorem lockedCardBudget_succ_mul_le (M : ℕ) :
    lockedCardBudget (M + 1) * 2 ^ M ≤ 2 ^ (6 * M + 3) := by
  have hcube (k : ℕ) : lockedCardBudget (k + 1) ≤ (k + 1) ^ 3 * 2 ^ (2 * k) := by
    induction k with
    | zero => simp [lockedCardBudget]
    | succ k ih =>
      rw [lockedCardBudget, show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
      nlinarith [show 0 < 2 ^ (2 * k) by positivity,
        show (k + 1) ^ 3 + (k + 2) ^ 2 * 4 ≤ (k + 2) ^ 3 * 4 by
          have : (k + 2) ^ 3 * 4 = (k + 1) ^ 3 + (k + 2) ^ 2 * 4 +
              (3 * k ^ 3 + 17 * k ^ 2 + 29 * k + 15) := by ring
          omega]
  exact ((Nat.mul_le_mul_right _ (hcube M)).trans <| Nat.mul_le_mul_right _ <|
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 3)).trans_eq <| by
    rw [← pow_mul, ← pow_add, ← pow_add, show (M + 1) * 3 + 2 * M + M = 6 * M + 3 by omega]

/-- Admissibility of `(A', E')` relative to `(L₀, words₀, E₀, locked₀)`: `E'` is automorphism-
invariant, agrees with `(words₀, E₀)` strictly below `L₀`, and preserves `E₀.value` on every
encoded query in `locked₀`. -/
private structure AdmissibleExt (ν₀ : FieldNaming) (L₀ : ℕ) (words₀ : Set (List Bool))
    (E₀ : ExtensionOracle words₀ 2) (locked₀ : Finset (List Bool))
    (A' : Set (List Bool)) (E' : ExtensionOracle A' 2) : Prop where
  autInv : E'.AutInvariant
  words_eq : ∀ w : List Bool, w.length < L₀ → (w ∈ A' ↔ w ∈ words₀)
  poly_eq : ∀ (p : ℕ) [Fact p.Prime] (k : ℕ) [NeZero k] (m : ℕ),
    m < L₀ → E'.poly p k m = E₀.poly p k m
  value_eq : ∀ e : ExtensionQuery, encExtensionQuery e ∈ locked₀ →
    E'.value ν₀ e.code e.point = E₀.value ν₀ e.code e.point

private theorem AdmissibleExt.refl {ν₀ : FieldNaming} {L₀ : ℕ} {words₀ : Set (List Bool)}
    {E₀ : ExtensionOracle words₀ 2} {locked₀ : Finset (List Bool)} (hinv : E₀.AutInvariant) :
    AdmissibleExt ν₀ L₀ words₀ E₀ locked₀ words₀ E₀ :=
  ⟨hinv, fun _ _ => Iff.rfl, fun _ _ _ _ _ _ => rfl, fun _ _ => rfl⟩

private theorem AdmissibleExt.trans {ν₀ : FieldNaming} {L₀ L₁ : ℕ} {W₀ W₁ W₂ : Set (List Bool)}
    {E₀ : ExtensionOracle W₀ 2} {E₁ : ExtensionOracle W₁ 2} {E₂ : ExtensionOracle W₂ 2}
    {lk₀ lk₁ : Finset (List Bool)} (hL : L₀ ≤ L₁) (hlk : lk₀ ⊆ lk₁)
    (h01 : AdmissibleExt ν₀ L₀ W₀ E₀ lk₀ W₁ E₁) (h12 : AdmissibleExt ν₀ L₁ W₁ E₁ lk₁ W₂ E₂) :
    AdmissibleExt ν₀ L₀ W₀ E₀ lk₀ W₂ E₂ :=
  ⟨h12.autInv,
    fun w hw => (h12.words_eq w (lt_of_lt_of_le hw hL)).trans (h01.words_eq w hw),
    fun p _ k _ m hm => (h12.poly_eq p k m (lt_of_lt_of_le hm hL)).trans (h01.poly_eq p k m hm),
    fun e he => (h12.value_eq e (hlk he)).trans (h01.value_eq e he)⟩

/-- State maintained across witness-locking and multiquadratic coding stages. -/
private structure StageBundle where
  words : Set (List Bool)
  ext : ExtensionOracle words 2
  autInv : ext.AutInvariant
  locked : Finset (List Bool)

/-- Tasks `(idx, inputLen)` scheduled at stage `M`. -/
private structure StageTask (enum : ℕ → NEXPCand) (M : ℕ) where
  idx : Fin (M + 1)
  inputLen : Fin (M + 1)
  stage_eq : stageOf enum idx.val inputLen.val = M

private def StageTask.equivSubtype (enum : ℕ → NEXPCand) (M : ℕ) :
    StageTask enum M ≃
      {pair : Fin (M + 1) × Fin (M + 1) // stageOf enum pair.1.val pair.2.val = M} where
  toFun t := ⟨(t.idx, t.inputLen), t.stage_eq⟩
  invFun p := ⟨p.val.1, p.val.2, p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

open Classical in
private noncomputable instance instFintypeStageTask (enum : ℕ → NEXPCand) (M : ℕ) :
    Fintype (StageTask enum M) :=
  Fintype.ofEquiv _ (StageTask.equivSubtype enum M).symm

/-- Pad `x : Fin n → Bool` with trailing `false` bits to `Fin M → Bool`. -/
private def padBitsToM {n M : ℕ} (x : Fin n → Bool) (j : Fin M) : Bool :=
  if hj : j.val < n then x ⟨j.val, hj⟩ else false

/-- Lock one task-input pair `(cand, x)` at stage `M`, freezing acceptance or rejection across all
extensions admissible relative to the returned `StageBundle`. -/
private theorem lock_single_input (ν₀ : FieldNaming) (L₀ M : ℕ) (cand : NEXPCand) (x : List Bool)
    (hclock : ∀ w : List Bool, w.length = 2 ^ cand.2.eval x.length →
      cand.1.clock (encProd encBits encBits (x, w)).length ≤ 2 ^ M)
    (cur : StageBundle) (hlen_cur : ∀ v ∈ cur.locked, v.length ≤ 2 ^ M) :
    ∃ next : StageBundle,
      AdmissibleExt ν₀ L₀ cur.words cur.ext cur.locked next.words next.ext ∧
      cur.locked ⊆ next.locked ∧
      next.locked.card ≤ cur.locked.card + 2 ^ M ∧
      (∀ v ∈ next.locked, v.length ≤ 2 ^ M) ∧
      ∀ (A'' : Set (List Bool)) (E'' : ExtensionOracle A'' 2),
        AdmissibleExt ν₀ L₀ next.words next.ext next.locked A'' E'' →
        (AcceptsCand cand (E''.language ν₀) x ↔ AcceptsCand cand (next.ext.language ν₀) x) := by
  classical
  by_cases hex : ∃ (A' : Set (List Bool)) (E' : ExtensionOracle A' 2),
      AdmissibleExt ν₀ L₀ cur.words cur.ext cur.locked A' E' ∧ AcceptsCand cand (E'.language ν₀) x
  · obtain ⟨A', E', hadm, w, hw_len, hw_acc⟩ := hex
    set inp := encProd encBits encBits (x, w)
    refine ⟨⟨A', E', hadm.autInv, cur.locked ∪ ((OracleComp.queriesWith
        (languageOracle (E'.language ν₀)) (cand.1.run inp)).map Prod.snd).toFinset⟩,
      hadm, Finset.subset_union_left,
      (Finset.card_union_le _ _).trans <| Nat.add_le_add_left ((List.toFinset_card_le _).trans <| by
        rw [List.length_map]
        exact (cand.1.length_queriesWith_run_le inp _).trans (hclock w hw_len)) _,
      fun v hv => (Finset.mem_union.mp hv).elim (hlen_cur v) fun hv =>
        let ⟨q, hq, hqv⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
        hqv ▸ (cand.1.length_le_of_mem_queriesWith_run inp _ q hq).trans (hclock w hw_len),
      fun A'' E'' hadm'' => iff_of_true ⟨w, hw_len,
        (interpret_languageOracle_congr (A := E'.language ν₀) (B := E''.language ν₀)
          (cand.1.accept inp) fun q hq => ExtensionOracle.mem_language_congr fun e he =>
            hadm''.value_eq e <| Finset.mem_union_right _ <| List.mem_toFinset.mpr <|
              he ▸ List.mem_map_of_mem
                (ClockedOracleMachine.queriesWith_accept .. ▸ hq)).1.trans hw_acc⟩
        ⟨w, hw_len, hw_acc⟩⟩
  · exact ⟨cur, .refl cur.autInv, subset_rfl, Nat.le_add_right _ _, hlen_cur,
      fun A'' E'' hadm'' => iff_of_false (fun h => hex ⟨A'', E'', hadm'', h⟩)
        (fun h => hex ⟨cur.words, cur.ext, .refl cur.autInv, h⟩)⟩

/-- Fold `lock_single_input` across a list of `(cand, x)` pairs at stage `M`. -/
private theorem lock_list (ν₀ : FieldNaming) (L₀ M : ℕ) (items : List (NEXPCand × List Bool))
    (hclock : ∀ cx ∈ items, ∀ w : List Bool, w.length = 2 ^ cx.1.2.eval cx.2.length →
      cx.1.1.clock (encProd encBits encBits (cx.2, w)).length ≤ 2 ^ M)
    (cur : StageBundle) (hlen_cur : ∀ v ∈ cur.locked, v.length ≤ 2 ^ M) :
    ∃ next : StageBundle,
      AdmissibleExt ν₀ L₀ cur.words cur.ext cur.locked next.words next.ext ∧
      cur.locked ⊆ next.locked ∧
      next.locked.card ≤ cur.locked.card + items.length * 2 ^ M ∧
      (∀ v ∈ next.locked, v.length ≤ 2 ^ M) ∧
      ∀ item ∈ items, ∀ (A'' : Set (List Bool)) (E'' : ExtensionOracle A'' 2),
        AdmissibleExt ν₀ L₀ next.words next.ext next.locked A'' E'' →
        (AcceptsCand item.1 (E''.language ν₀) item.2 ↔
          AcceptsCand item.1 (next.ext.language ν₀) item.2) := by
  induction items generalizing cur with
  | nil => exact ⟨cur, .refl cur.autInv, subset_rfl, by simp, hlen_cur, fun _ h => nomatch h⟩
  | cons head tail ih =>
    obtain ⟨mid, hadm₁, hsub₁, hcard₁, hlen₁, hlock₁⟩ :=
      lock_single_input ν₀ L₀ M head.1 head.2 (hclock head List.mem_cons_self) cur hlen_cur
    obtain ⟨fin, hadm₂, hsub₂, hcard₂, hlen₂, hlock₂⟩ :=
      ih (fun cx hc => hclock cx (List.mem_cons_of_mem _ hc)) mid hlen₁
    exact ⟨fin, hadm₁.trans le_rfl hsub₁ hadm₂, hsub₁.trans hsub₂,
      by simp only [List.length_cons]; nlinarith, hlen₂, fun item hitem A'' E'' hadm'' =>
        (List.mem_cons.mp hitem).elim
          (fun h => h ▸ (hlock₁ A'' E'' (hadm₂.trans le_rfl hsub₂ hadm'')).trans
            (hlock₁ fin.words fin.ext hadm₂).symm)
          fun h => hlock₂ item h A'' E'' hadm''⟩

/-- Package a patched arity-`L₀` Boolean slice `f'` and automorphism-invariant multiquadratic
extension `p'` into a new `StageBundle` agreeing with `mid` below `L₀` and on `mid.locked`.
Keeping `f'` and `p'` as parameters prevents `whnf` from unfolding stage witnesses. -/
private theorem exists_coded_bundle (ν₀ : FieldNaming) (L₀ : ℕ) (mid : StageBundle)
    (f' : (Fin L₀ → Bool) → Bool)
    (p' : ∀ i : FieldOrder, MvPolynomial (Fin L₀) (GaloisField i.1 i.2))
    (hp'_deg : ∀ i, p' i ∈ restrictDegree (Fin L₀) (GaloisField i.1 i.2) 2)
    (hp'_ext : ∀ i (z : Fin L₀ → Bool),
      eval (bitPoint z) (p' i) = bitVal (GaloisField i.1 i.2) (f' z))
    (hp'_inv : ∀ (i : FieldOrder) (g : GaloisField i.1 i.2 ≃+* GaloisField i.1 i.2),
      map (g : GaloisField i.1 i.2 →+* GaloisField i.1 i.2) (p' i) = p' i)
    (hp'_locked : ∀ e : ExtensionQuery, encExtensionQuery e ∈ mid.locked →
      ∀ h : e.point.length = L₀,
        eval (fun j => ν₀ e.code (e.point.get (j.cast h.symm))) (p' e.fieldOrder) =
          eval (fun j => ν₀ e.code (e.point.get (j.cast h.symm)))
            (mid.ext.poly e.code.p e.code.f.natDegree L₀)) :
    ∃ next : StageBundle,
      next.locked = mid.locked ∧
      AdmissibleExt ν₀ L₀ mid.words mid.ext mid.locked next.words next.ext ∧
      (∀ z : Fin L₀ → Bool, List.ofFn z ∈ next.words ↔ f' z = true) := by
  classical
  let words₂ : Set (List Bool) := {u | if hu : u.length = L₀ then
    f' (fun i : Fin L₀ => u[i.val]'(i.isLt.trans_eq hu.symm)) = true else u ∈ mid.words}
  have hofFn (z : Fin L₀ → Bool) : List.ofFn z ∈ words₂ ↔ f' z = true := by simp [words₂]
  let ext₂ : ExtensionOracle words₂ 2 :=
    ⟨fun p _ k _ m₀ => if hm : m₀ = L₀ then hm ▸ p' (mkFieldOrder p k) else mid.ext.poly p k m₀,
      fun p _ k _ m₀ => match m₀, eq_or_ne m₀ L₀ with
        | _, .inl rfl => (dite_eq_left rfl).symm ▸ hp'_deg (mkFieldOrder p k)
        | _, .inr hm => (dite_eq_right hm).symm ▸ mid.ext.poly_mem_restrictDegree p k _,
      fun p _ k _ m₀ z => by
        rcases eq_or_ne m₀ L₀ with rfl | hm
        · simp only [↓reduceDIte, hofFn, Bool.decide_eq_true]
          exact hp'_ext (mkFieldOrder p k) z
        · simp [hm, mid.ext.eval_poly, words₂]⟩
  have hinv₂ : ext₂.AutInvariant := fun p _ k _ m₀ g => by
    rcases eq_or_ne m₀ L₀ with rfl | hm
    · simp only [ext₂, ↓reduceDIte]
      exact hp'_inv (mkFieldOrder p k) g
    · simpa [ext₂, hm] using mid.autInv p k m₀ g
  refine ⟨⟨words₂, ext₂, hinv₂, mid.locked⟩, rfl,
    ⟨hinv₂, fun u hu => by simp only [words₂, Set.mem_ofPred_eq, Nat.ne_of_lt hu, ↓reduceDIte],
      fun _ _ _ _ m₀ hm₀ => dite_eq_right (Nat.ne_of_lt hm₀), fun e he => ?_⟩, hofFn⟩
  rcases eq_or_ne e.point.length L₀ with hlen | hne
  · cases hlen
    simpa [ExtensionOracle.value, ext₂] using congrArg (ν₀ e.code).symm (hp'_locked e he rfl)
  · simp [ExtensionOracle.value, ext₂, hne]

open Classical in
/-- Lemma 4.5 + Galois averaging at arity `L₀` using `Algebrization.exists_query_points`:
there is a bad cube subset `Bad` of size `≤ mid.locked.card * ℓ` such that any Boolean function `f'`
agreeing with `mid.words` on `Bad` can be realized at arity `L₀` by an admissible bundle. -/
private theorem exists_galois_patched_bundle (ν₀ : FieldNaming) (L₀ ℓ : ℕ) (mid : StageBundle)
    (hlen : ∀ v ∈ mid.locked, v.length ≤ ℓ) :
    ∃ Bad : Finset (Fin L₀ → Bool), Bad.card ≤ mid.locked.card * ℓ ∧
      ∀ f' : (Fin L₀ → Bool) → Bool,
        (∀ w ∈ Bad, f' w = decide (List.ofFn w ∈ mid.words)) →
        ∃ next : StageBundle,
          next.locked = mid.locked ∧
          AdmissibleExt ν₀ L₀ mid.words mid.ext mid.locked next.words next.ext ∧
          ∀ z : Fin L₀ → Bool, List.ofFn z ∈ next.words ↔ f' z = true := by
  classical
  obtain ⟨Y, hY_sum, hY_closed, hY_mem⟩ := exists_query_points ν₀ L₀ ℓ mid.locked hlen
  obtain ⟨Bad, hBad_le, hpatch⟩ := exists_card_le_forall_exists_mem_restrictDegree_two
    (F := fun i : FieldOrder => GaloisField i.1 i.2) (fun z => decide (List.ofFn z ∈ mid.words))
    (fun i => mid.ext.poly i.1 i.2 L₀) (fun i => mid.ext.poly_mem_restrictDegree i.1 i.2 L₀)
    (fun i z => mid.ext.eval_poly i.1 i.2 L₀ z) Y (mid.locked.card * ℓ) hY_sum
  refine ⟨Bad, hBad_le, fun f' hf'_bad => ?_⟩
  obtain ⟨P, hP⟩ := hpatch f' hf'_bad
  choose p' hp'_deg hp'_ext hp'_agree hp'_fix using fun i : FieldOrder =>
    exists_forall_map_eq_self (K := ZMod i.1) (hP i).1 f' (hP i).2.1 (Y i : Set _)
      (hY_closed i) (fun g => mid.autInv i.1 i.2 L₀ g.toRingEquiv) (hP i).2.2
  exact exists_coded_bundle ν₀ L₀ mid f' p' hp'_deg hp'_ext
    (fun i g => hp'_fix i (AlgEquiv.ofCommutes (e := g) fun a =>
      RingHom.congr_fun (Subsingleton.elim (g.toRingHom.comp (algebraMap _ _)) (algebraMap _ _)) a))
    (fun e he h => hp'_agree e.fieldOrder _ (hY_mem e he h))

/-- Clean-prefix assignment for stage `M`: given a bad set of at most `2 ^ (6 * M + 3)` words of
length `codeArity M`, embeds every `StageTask enum M` into a prefix whose entire `2 ^ M`-word block
avoids `Bad`. -/
private theorem exists_clean_prefix_embedding (enum : ℕ → NEXPCand) (M : ℕ)
    (Bad : Finset (Fin (codeArity M) → Bool)) (hBad : Bad.card ≤ 2 ^ (6 * M + 3))
    (hcard_tasks : Fintype.card (StageTask enum M) ≤ (M + 1) ^ 2) :
    ∃ prefAssign : StageTask enum M ↪ Fin (7 * M + 10) → Bool,
      ∀ (t : StageTask enum M) (w : Fin (codeArity M) → Bool),
        w ∈ Bad → prefAssign t ≠ fun i => w (Fin.castAdd M i) := by
  classical
  let projPref (w : Fin (codeArity M) → Bool) : Fin (7 * M + 10) → Bool :=
    fun i => w (Fin.castAdd M i)
  set CleanPrefs : Finset (Fin (7 * M + 10) → Bool) := Finset.univ \ Bad.image projPref
  have hle : Fintype.card (StageTask enum M) ≤ Fintype.card CleanPrefs := by
    have hts : (M + 1) ^ 2 ≤ 2 ^ (6 * M + 3) := (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2).trans
      ((pow_mul ..).symm.trans_le (Nat.pow_le_pow_right two_pos (by omega)))
    have hbig : 2 * 2 ^ (6 * M + 3) ≤ 2 ^ (7 * M + 10) :=
      (pow_succ' 2 _).symm.trans_le (Nat.pow_le_pow_right two_pos (by omega))
    have := Finset.card_image_le (s := Bad) (f := projPref)
    simp only [CleanPrefs, Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; omega
  exact ⟨(Fintype.equivFin _).toEmbedding.trans <| (Fin.castLEEmb hle).trans <|
      (Fintype.equivFin CleanPrefs).symm.toEmbedding.trans (Function.Embedding.subtype _),
    fun t w hw ht => (Finset.mem_sdiff.mp ((Fintype.equivFin CleanPrefs).symm _).property).2
      ((show _ = projPref w from ht) ▸ Finset.mem_image_of_mem projPref hw)⟩

/-- One complete stage `M`: witness locking for all stage-`M` tasks followed by automorphism-
invariant multiquadratic coding at `codeArity M`. -/
private theorem coding_stage (ν₀ : FieldNaming) (enum : ℕ → NEXPCand) (M : ℕ)
    (cur : StageBundle) (hcur_card : cur.locked.card ≤ lockedCardBudget M)
    (hcur_len : ∀ v ∈ cur.locked, v.length ≤ 2 ^ M) :
    ∃ next : StageBundle,
      next.locked.card ≤ lockedCardBudget (M + 1) ∧
      (∀ v ∈ next.locked, v.length ≤ 2 ^ (M + 1)) ∧
      AdmissibleExt ν₀ (codeArity M) cur.words cur.ext cur.locked next.words next.ext ∧
      cur.locked ⊆ next.locked ∧
      ∀ t : StageTask enum M,
        ∃ z_prefix : Fin (7 * M + 10) → Bool,
          ∀ (A'' : Language Bool) (E'' : ExtensionOracle A'' 2),
            AdmissibleExt ν₀ (codeArity (M + 1)) next.words next.ext next.locked A'' E'' →
            ∀ x : Fin t.inputLen.val → Bool,
              (AcceptsCand (enum t.idx.val) (E''.language ν₀) (List.ofFn x) ↔
                A''.slice (codeArity M) (Fin.append z_prefix (padBitsToM x)) = true) := by
  classical
  set L₀ := codeArity M
  let QueryItem := Σ t : StageTask enum M, Fin t.inputLen.val → Bool
  let itemList :=
    (Finset.univ : Finset QueryItem).toList.map fun q => (enum q.1.idx.val, List.ofFn q.2)
  have hcard_tasks : Fintype.card (StageTask enum M) ≤ (M + 1) ^ 2 :=
    Fintype.card_congr (StageTask.equivSubtype enum M) ▸
      (Fintype.card_subtype_le _).trans (by simp [sq])
  obtain ⟨mid, hadm_mid, hsub_mid, hcard_mid, hlen_mid, hlock_mid⟩ :=
    lock_list ν₀ L₀ M itemList (fun cx hcx w hw => by
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hcx
      simpa only [List.length_ofFn, q.1.stage_eq] using
        clock_le_two_pow_stageOf enum q.1.idx.val (List.ofFn q.2) w hw) cur hcur_len
  have hmid_budget : mid.locked.card ≤ lockedCardBudget (M + 1) := by
    have hlen : itemList.length ≤ (M + 1) ^ 2 * 2 ^ M := by
      simpa [itemList, QueryItem, Fintype.card_sigma] using
        (Finset.sum_le_sum fun t : StageTask enum M => fun _ =>
          Nat.pow_le_pow_right two_pos (Nat.le_of_lt_succ t.inputLen.isLt)).trans <| by
            simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul] using
              Nat.mul_le_mul_right (2 ^ M) hcard_tasks
    rw [lockedCardBudget, two_mul, pow_add, ← mul_assoc]
    nlinarith [Nat.mul_le_mul_right (2 ^ M) hlen]
  obtain ⟨Bad, hBad_le, hpatch_bundle⟩ := exists_galois_patched_bundle ν₀ L₀ (2 ^ M) mid hlen_mid
  obtain ⟨prefAssign, hpref_clean⟩ := exists_clean_prefix_embedding enum M Bad
    (hBad_le.trans ((Nat.mul_le_mul_right _ hmid_budget).trans (lockedCardBudget_succ_mul_le M)))
    hcard_tasks
  let projPref (w : Fin L₀ → Bool) : Fin (7 * M + 10) → Bool := fun i => w (Fin.castAdd M i)
  let f' (w : Fin L₀ → Bool) : Bool :=
    if hex : ∃ t : StageTask enum M, prefAssign t = projPref w then
      let t := hex.choose
      decide (AcceptsCand (enum t.idx.val) (mid.ext.language ν₀)
        (List.ofFn fun i : Fin t.inputLen.val => w (Fin.natAdd (7 * M + 10)
          ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ t.inputLen.isLt)⟩)))
    else decide (List.ofFn w ∈ mid.words)
  obtain ⟨next, hnext_lk, hadm_mid_next, hofFn_mem⟩ := hpatch_bundle f' fun w hw =>
    dite_eq_right fun ⟨t, ht⟩ => hpref_clean t w hw ht
  refine ⟨next, (congrArg Finset.card hnext_lk).trans_le hmid_budget,
    fun v hv => (hlen_mid v (hnext_lk ▸ hv)).trans (Nat.pow_le_pow_right two_pos (Nat.le_succ M)),
    hadm_mid.trans le_rfl hsub_mid hadm_mid_next, hnext_lk ▸ hsub_mid,
    fun t => ⟨prefAssign t, fun A'' E'' hadm_A'' x => ?_⟩⟩
  set w_code := Fin.append (prefAssign t) (padBitsToM (M := M) x)
  have hpref_w : projPref w_code = prefAssign t := funext fun _ => Fin.append_left ..
  have hf'_eval : f' w_code =
      decide (AcceptsCand (enum t.idx.val) (mid.ext.language ν₀) (List.ofFn x)) := by
    have hex : ∃ t' : StageTask enum M, prefAssign t' = projPref w_code := ⟨t, hpref_w.symm⟩
    simp only [f', dite_eq_left hex]
    have ht_eq : hex.choose = t := prefAssign.injective (hex.choose_spec.trans hpref_w)
    generalize hex.choose = t' at ht_eq ⊢
    cases ht_eq
    exact congrArg (fun u => decide (AcceptsCand _ _ (List.ofFn u))) <|
      funext fun i => by simp only [w_code, Fin.append_right, padBitsToM, i.isLt, ↓reduceDIte]
  rw [Bool.eq_iff_iff.mpr <| Language.slice_eq_true_iff.trans <|
    (hadm_A''.words_eq _ (by simp only [List.length_ofFn, L₀, codeArity]; omega)).trans
      (hofFn_mem w_code), hf'_eval, decide_eq_true_eq]
  exact hlock_mid _ (List.mem_map.mpr ⟨⟨t, x⟩, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩)
    A'' E'' (hadm_mid_next.trans (by dsimp only [L₀, codeArity]; omega) (hnext_lk ▸ subset_rfl)
      hadm_A'')

/-- Inverse-limit construction iterating `coding_stage` across all stages `M : ℕ`: yields an
automorphism-invariant multiquadratic extension `(A_inf, E_inf)` encoding every stage task's
`AcceptsCand` truth table in a single `codeArity M`-bit slice of `A_inf`. -/
private theorem exists_limit_oracle (ν₀ : FieldNaming) (enum : ℕ → NEXPCand) :
    ∃ (A_inf : Language Bool) (E_inf : ExtensionOracle A_inf 2),
      E_inf.AutInvariant ∧
      ∀ (M : ℕ) (t : StageTask enum M),
        ∃ z_prefix : Fin (7 * M + 10) → Bool,
          ∀ x : Fin t.inputLen.val → Bool,
            (AcceptsCand (enum t.idx.val) (E_inf.language ν₀) (List.ofFn x) ↔
              A_inf.slice (codeArity M) (Fin.append z_prefix (padBitsToM x)) = true) := by
  classical
  let seq : (M : ℕ) →
      {b : StageBundle // b.locked.card ≤ lockedCardBudget M ∧ ∀ v ∈ b.locked, v.length ≤ 2 ^ M} :=
    Nat.rec ⟨⟨∅, ⟨fun _ _ _ _ _ => 0, fun _ _ _ _ _ => Submodule.zero_mem _,
        fun _ _ _ _ _ _ => by simp [bitVal]⟩, fun _ _ _ _ _ _ => map_zero _, ∅⟩,
      le_rfl, fun _ h => nomatch h⟩ fun M prev =>
      let hst := coding_stage ν₀ enum M prev.val prev.property.1 prev.property.2
      ⟨hst.choose, hst.choose_spec.1, hst.choose_spec.2.1⟩
  have hstep (M : ℕ) :=
    (coding_stage ν₀ enum M (seq M).val (seq M).property.1 (seq M).property.2).choose_spec
  have hadm_le {M₁ M₂ : ℕ} (hle : M₁ ≤ M₂) :
      AdmissibleExt ν₀ (codeArity M₁) (seq M₁).val.words (seq M₁).val.ext (seq M₁).val.locked
        (seq M₂).val.words (seq M₂).val.ext ∧ (seq M₁).val.locked ⊆ (seq M₂).val.locked :=
    Nat.le_induction ⟨.refl (seq M₁).val.autInv, subset_rfl⟩
      (fun k _ ih => ⟨ih.1.trans (by dsimp only [codeArity]; omega) ih.2 (hstep k).2.2.1,
        ih.2.trans (hstep k).2.2.2.1⟩) M₂ hle
  let A_inf : Language Bool := {w | w ∈ (seq w.length).val.words}
  have hA_agree (M : ℕ) (w : List Bool) (hw : w.length < codeArity M) :
      w ∈ (A_inf : Set (List Bool)) ↔ w ∈ (seq M).val.words :=
    (le_total w.length M).elim
      (fun h => ((hadm_le h).1.words_eq w (by dsimp only [codeArity]; omega)).symm)
      fun h => (hadm_le h).1.words_eq w hw
  let E_inf : ExtensionOracle A_inf 2 :=
    ⟨fun p _ k _ m => (seq m).val.ext.poly p k m,
      fun p _ k _ m => (seq m).val.ext.poly_mem_restrictDegree p k m,
      fun p _ k _ m z => ((seq m).val.ext.eval_poly ..).trans <| congrArg (bitVal _) <|
        decide_eq_decide.mpr
          (hA_agree m _ (by simp only [List.length_ofFn, codeArity]; omega)).symm⟩
  have hext_agree (M p) [Fact p.Prime] (k) [NeZero k] (m) (hm : m < codeArity M) :
      E_inf.poly p k m = (seq M).val.ext.poly p k m :=
    (le_total m M).elim
      (fun h => ((hadm_le h).1.poly_eq p k m (by dsimp only [codeArity]; omega)).symm)
      fun h => (hadm_le h).1.poly_eq p k m hm
  exact ⟨A_inf, E_inf, fun p _ k _ m g => (seq m).val.autInv p k m g, fun M t =>
    let ⟨z_prefix, hz⟩ := (hstep M).2.2.2.2 t
    ⟨z_prefix, hz A_inf E_inf ⟨fun p _ k _ m g => (seq m).val.autInv p k m g, hA_agree (M + 1),
      fun p _ k _ m => hext_agree (M + 1) p k m, fun e he => (congrArg (ν₀ e.code).symm <| by
        rw [hext_agree (max (M + 1) e.point.length) e.code.p e.code.f.natDegree e.point.length
          (by dsimp only [codeArity]; omega)]).trans
        ((hadm_le (le_max_left (M + 1) e.point.length)).1.value_eq e he)⟩⟩⟩

/-- Shared single-query-layer circuit witness underlying
`exists_NEXPWithOracle_extension_subset_PPolyOracle`: there exist a Boolean oracle `A` and a
multiquadratic extension oracle `E : ExtensionOracle A 2` such that under every naming
`ν : FieldNaming` of the finite fields, every language in `NEXPWithOracle (E.language ν) encBits`
is computed at each input length `n` by a single 2-layer lookup circuit
`(queryLayer src).comp (constLayer n)` of polynomially bounded query arity `q ≤ s n`. -/
theorem exists_NEXPWithOracle_extension_singleQuery_circuits :
    ∃ (A : Language Bool) (E : ExtensionOracle A 2), ∀ ν : FieldNaming,
      ∀ L : Language Bool,
        (L : Set (List Bool)) ∈ NEXPWithOracle (E.language ν) encBits →
          ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧
            ∀ n : ℕ, ∃ (q : ℕ) (src : Fin 1 → Fin q → Source n),
              q ≤ s n ∧
              ((queryLayer src).comp (constLayer n)).Computes
                (oracleInterpretation A) (single (L.slice n)) := by
  classical
  have : Nonempty NEXPCand := ⟨(⟨0, 1, ⟨0, fun _ _ _ _ _ => .query () 0⟩, 0, 0⟩, 0)⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat NEXPCand
  obtain ⟨A_inf, E_inf, hinv_inf, hcode_inf⟩ := exists_limit_oracle (Classical.arbitrary _) enum
  refine ⟨A_inf, E_inf, fun ν L hL => ?_⟩
  rw [ExtensionOracle.language_eq_of_autInvariant hinv_inf ν (Classical.arbitrary _)] at hL
  obtain ⟨p, V, hV, hVer⟩ := hL
  obtain ⟨mach, hmach⟩ := ClockedOracleMachine.exists_interpret_accept_eq hV
  obtain ⟨idx, hidx⟩ := henum (mach, p)
  refine ⟨fun n => codeArity (stageOf enum idx n), by
    convert (by fun_prop : PolynomiallyBounded fun n =>
      codeArity (idx + n + mach.clockCoeff + mach.clockDegree * (n + p.eval n + 3))) using 1
    exact funext fun _ => by simp only [stageOf, hidx], fun n => ?_⟩
  set M := stageOf enum idx n
  let t : StageTask enum M :=
    ⟨⟨idx, by dsimp only [M, stageOf]; omega⟩, ⟨n, by dsimp only [M, stageOf]; omega⟩, rfl⟩
  obtain ⟨z_pref, hz_spec⟩ := hcode_inf M t
  let src : Fin 1 → Fin (codeArity M) → Source n := fun _ =>
    Fin.addCases (fun i => .inr (z_pref i)) fun j =>
      if hj : j.val < n then .inl ⟨j.val, hj⟩ else .inr false
  refine ⟨codeArity M, src, le_rfl, fun x => funext fun o => ?_⟩
  obtain rfl : o = 0 := Subsingleton.elim o 0
  have hsub_eq : substitute (src 0) x = Fin.append z_pref (padBitsToM (M := M) x) :=
    funext <| Fin.addCases (fun i => by simp [src, substitute, Fin.append_left]) fun j => by
      by_cases hj : j.val < n <;> simp [src, substitute, Fin.append_right, padBitsToM, hj]
  rw [single, Circuit.eval_comp, eval_queryLayer, hsub_eq, Bool.eq_iff_iff, ← hz_spec x,
    Language.slice_eq_true_iff]
  refine Iff.trans ?_ (hVer (List.ofFn x)).symm
  simp only [AcceptsCand, t, hidx, List.length_ofFn, encBits_apply]
  exact exists_congr fun w => and_congr_right fun _ => by rw [hmach (List.ofFn x, w)]

/-- **Aaronson–Wigderson `NEXP ⊄ P/poly` algebrization barrier**
(the polynomial-size `NEXP^{Ã} ⊆ P^A/poly` consequence on p. 27 following
[Aaronson and Wigderson, Section 5.3, Theorem 5.6 (pp. 26–27)][AaronsonWigderson2009]; does not
formalize the linear-size `NTIME^{Ã}(2^n) ⊂ SIZE^A(n)` bound of Theorem 5.6 itself): there exist a
Boolean oracle `A : Language Bool` and a multiquadratic extension oracle `E : ExtensionOracle A 2`
such that under every naming `ν : FieldNaming` of the finite fields, every language in
`NEXPWithOracle (E.language ν) encBits` belongs to `PPolyOracle A` (and hence also to
`PPolyOracle (E.language ν)`). -/
theorem exists_NEXPWithOracle_extension_subset_PPolyOracle :
    ∃ (A : Language Bool) (E : ExtensionOracle A 2), ∀ ν : FieldNaming,
      ∀ L : Language Bool,
        (L : Set (List Bool)) ∈ NEXPWithOracle (E.language ν) encBits →
          L ∈ PPolyOracle A ∧ L ∈ PPolyOracle (E.language ν) := by
  classical
  obtain ⟨A_inf, E_inf, hcirc⟩ := exists_NEXPWithOracle_extension_singleQuery_circuits
  refine ⟨A_inf, E_inf, fun ν L hL => ?_⟩
  obtain ⟨s, hs, hspec⟩ := hcirc ν L hL
  choose q src hq hcomp using hspec
  have hPPolyA : L ∈ PPolyOracle A_inf :=
    ⟨fun n => (queryLayer (src n)).comp (constLayer n), fun n => max 3 (s n), by fun_prop,
      fun n => ⟨by simp [Circuit.size_comp, size_constLayer, size_queryLayer],
        ((fanInAtMost_queryLayer _).mono ((hq n).trans (le_max_right 3 _))).comp
          (fanInAtMost_constLayer n _), hcomp n⟩⟩
  exact ⟨hPPolyA, E_inf.PPolyOracle_subset_language ν hPPolyA⟩

end NonUniformNEXPCollapse

end Cslib.Complexity
