/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.VOLE.HigherDegreeCheck.Algebra
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import Mathlib.Data.Fintype.Pi
import CslibFrontier.Crypto.Protocols.VOLE.HigherDegreeCheck.Check
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Probability.LinearCombination
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Tactic.UniformRelabel

/-!
# ACT V1 domain-separated random linear combination and Round-2+3 QuickSilver checks

This module formalizes finite trailing-byte domain separation for ACT V1's random linear
combination (`l = H(chal2 || domain)` with trailing byte `0x30`, separated from FAEST v3 `H_i`
and `vole-mole` `H_2^4` trailing bytes) and conditional single-shot Round-2+3 interactive
QuickSilver soundness in the random oracle model:

* `actRLCDomainByte`, `faestTrailingDomainBytes`, `ByteMsg`, `FaestTaggedMsg`,
  `appendDomainByteFin`, `appendFaestDomainByteFin`, `disjoint_range_actRLC_faestDomainByteFin`,
  `uniform_split_of_disjoint_range`: splitting a single uniform finite random oracle table along
  disjoint-range embeddings into independent uniform tables.
* `foldedConstraint`: Round-2 RLC folded degree-`≤ d` constraint polynomial.
* `toOuterMeasure_actV1_qs_of_zkBinding_le`,
  `toOuterMeasure_actV1_domainSeparated_qs_of_zkBinding_le`, `toOuterMeasure_actV1_foldedQS_le`:
  single-shot interactive Round-2+3 error bounds
  `q * δ_K + (1 / |F| + (1 - 1 / |F|) * (ε_zk + d / |C|))` (conditional on `hzk` and `hdegQ`,
  not modeling concrete `VOLEHash` / `ZKHash` constructions or Fiat–Shamir multi-round soundness).

## Main definitions

* `Cslib.Crypto.Protocols.VOLE.actRLCDomainByte`, `faestTrailingDomainBytes`, `ByteMsg`,
  `FaestTaggedMsg`, `appendDomainByteFin`, `appendFaestDomainByteFin`, `foldedConstraint`:
  ACT V1 RLC polynomial folding and finite trailing-byte domain separation.

## Main results

* `Cslib.Crypto.Protocols.VOLE.actRLCDomainByte_notMem_faest`,
  `Cslib.Crypto.Protocols.VOLE.disjoint_range_actRLC_faestDomainByteFin`,
  `Cslib.Crypto.Protocols.VOLE.uniform_split_of_disjoint_range`: trailing-byte separation and
  single-RO table splitting.
* `Cslib.Crypto.Protocols.VOLE.natDegree_foldedConstraint_le`,
  `Cslib.Crypto.Protocols.VOLE.coeff_foldedConstraint`: degree and leading coefficient of folded
  RLC constraints.
* `Cslib.Crypto.Protocols.VOLE.toOuterMeasure_actV1_qs_of_zkBinding_le`,
  `Cslib.Crypto.Protocols.VOLE.toOuterMeasure_actV1_domainSeparated_qs_of_zkBinding_le`,
  `Cslib.Crypto.Protocols.VOLE.toOuterMeasure_actV1_foldedQS_le`: conditional Round-2+3
  QuickSilver steps and `foldedConstraint` specialization.

## References

* [BaumEtAl2026FAEST]
* [VOLEACT2026]
* [VoleMole2026]
-/

public section

namespace Cslib.Crypto.Protocols.VOLE

open Probability RandomOracle
open scoped BigOperators ENNReal

section ACTV1RLC

/-- Trailing byte `'0' = 0x30` of `vole-mole`'s ACT Spend RLC domain separator `"rata\x00l0"`
([VoleMole2026], `src/dst.hpp:44`,
`ACT_SPEND_COMBINE_DST = make_dst("rata", act::VERSION, 'l', '0')`, appended after `chal2` in
`src/act/spend.hpp:383` and hashed in `src/uov/circuit.hpp:63–64`). -/
@[expose] def actRLCDomainByte : Fin 256 := 0x30

/-- Trailing domain-separator bytes reserved by FAEST v3 ([BaumEtAl2026FAEST], Section 3.3:
`0` for `H_0` BAVC commitment key derivation, `1` for `H_1`, `3..5` for `H_3..H_5`,
`8..11` for `H_2^0..H_2^3`) together with `12` (`H_2^4` in [VoleMole2026], `src/voleith.hpp:126`).
-/
@[expose] def faestTrailingDomainBytes : Finset (Fin 256) := {0, 1, 3, 4, 5, 8, 9, 10, 11, 12}

/-- ACT's RLC trailing byte `0x30` does not collide with the FAEST v3 `H_i` bytes or `vole-mole`'s
`H_2^4 = 12` in `faestTrailingDomainBytes` (`vole-mole`'s own 7-byte tags share `0x30` via a
separate penultimate purpose byte and are outside this single-trailing-byte model). -/
theorem actRLCDomainByte_notMem_faest : actRLCDomainByte ∉ faestTrailingDomainBytes := by
  decide

/-- Fixed-length `n`-byte message (`Fin n → Fin 256`), forming a finite key domain for uniform
random oracle tables. -/
abbrev ByteMsg (n : ℕ) : Type := Fin n → Fin 256

/-- Fixed-length `n`-byte message paired with a trailing FAEST v3 `H_i` / `vole-mole` `H_2^4` byte
in `faestTrailingDomainBytes`. -/
abbrev FaestTaggedMsg (n : ℕ) : Type :=
  ByteMsg n × {b : Fin 256 // b ∈ faestTrailingDomainBytes}

/-- Append trailing domain-separator byte `b` to a fixed-length message `msg : ByteMsg n`,
producing an `(n + 1)`-byte message in `ByteMsg (n + 1)`. -/
@[expose] def appendDomainByteFin {n : ℕ} (b : Fin 256) : ByteMsg n ↪ ByteMsg (n + 1) where
  toFun msg := Fin.snoc (α := fun _ => Fin 256) msg b
  inj' m₁ m₂ h := funext fun i => by
    simpa only [Fin.snoc_castSucc] using congrFun h (Fin.castSucc i)

/-- Embed a `(msg, b) : FaestTaggedMsg n` pair into `ByteMsg (n + 1)` by appending its trailing
FAEST v3 `H_i` / `vole-mole` `H_2^4` separator byte `b.1`. -/
@[expose] def appendFaestDomainByteFin {n : ℕ} : FaestTaggedMsg n ↪ ByteMsg (n + 1) where
  toFun | ⟨msg, b, _⟩ => Fin.snoc (α := fun _ => Fin 256) msg b
  inj' p₁ p₂ h := by
    rcases p₁ with ⟨m₁, b₁, hb₁⟩
    rcases p₂ with ⟨m₂, b₂, hb₂⟩
    refine Prod.ext (funext fun i => ?_) (Subtype.ext ?_)
    · simpa only [Fin.snoc_castSucc] using congrFun h (Fin.castSucc i)
    · simpa only [Fin.snoc_last] using congrFun h (Fin.last n)

/-- ACT's trailing byte `actRLCDomainByte` (`0x30`) separates `ByteMsg n` RLC queries from all
`FaestTaggedMsg n` queries (FAEST v3 `H_i` bytes plus `vole-mole`'s `H_2^4 = 12`) inside the
shared finite domain `ByteMsg (n + 1)`. -/
theorem disjoint_range_actRLC_faestDomainByteFin (n : ℕ) :
    Disjoint (Set.range (appendDomainByteFin (n := n) actRLCDomainByte))
      (Set.range (appendFaestDomainByteFin (n := n))) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨m₁, rfl⟩ ⟨⟨m₂, b, hb⟩, heq⟩
  have hlast : Fin.snoc (α := fun _ => Fin 256) m₂ b (Fin.last n) =
      Fin.snoc (α := fun _ => Fin 256) m₁ actRLCDomainByte (Fin.last n) :=
    congrFun heq (Fin.last n)
  rw [Fin.snoc_last, Fin.snoc_last] at hlast
  exact actRLCDomainByte_notMem_faest (hlast ▸ hb)

/-- Restricting a single uniform random oracle table `H : K_all → V` along embeddings `ι₁, ι₂` with
disjoint ranges produces two independent uniform random oracle tables. -/
theorem uniform_split_of_disjoint_range {K_all K₁ K₂ V : Type*}
    [Fintype K_all] [DecidableEq K_all] [Fintype K₁] [DecidableEq K₁]
    [Fintype K₂] [DecidableEq K₂] [Fintype V] [Nonempty V]
    (ι₁ : K₁ ↪ K_all) (ι₂ : K₂ ↪ K_all) (hdisj : Disjoint (Set.range ι₁) (Set.range ι₂)) :
    (PMF.uniformOfFintype (K_all → V)).map
        (fun H => (fun k₁ => H (ι₁ k₁), fun k₂ => H (ι₂ k₂))) =
      (PMF.uniformOfFintype (K₁ → V)).bind fun H₁ =>
        (PMF.uniformOfFintype (K₂ → V)).map fun H₂ => (H₁, H₂) := by
  let e : K₁ ⊕ K₂ ↪ K_all := ⟨Sum.elim ι₁ ι₂, by
    rintro (k₁ | k₁) (k₂ | k₂) h
    · exact congrArg Sum.inl (ι₁.injective h)
    · exact (Set.disjoint_left.mp hdisj ⟨k₁, rfl⟩ ⟨k₂, h.symm⟩).elim
    · exact (Set.disjoint_left.mp hdisj ⟨k₂, rfl⟩ ⟨k₁, h⟩).elim
    · exact congrArg Sum.inr (ι₂.injective h)⟩
  rw [show (fun H : K_all → V => (fun k₁ => H (ι₁ k₁), fun k₂ => H (ι₂ k₂))) =
      Equiv.sumArrowEquivProdArrow K₁ K₂ V ∘ fun H x => H (e x) from rfl,
    ← PMF.map_comp, PMF.uniformOfFintype_pi_map_comp_embedding e]
  relabel_uniform (Equiv.sumArrowEquivProdArrow K₁ K₂ V)

section FoldedRLC

variable {F : Type} [CommRing F]

/-- Folded degree-`≤ d` constraint polynomial `∑ j, C (l j) * P j` produced by Round-2 RLC
coefficients `l : Fin m → F`. -/
@[expose] noncomputable def foldedConstraint {m : ℕ} (P : Fin m → Polynomial F)
    (l : Fin m → F) : Polynomial F :=
  ∑ j : Fin m, Polynomial.C (l j) * P j

theorem natDegree_foldedConstraint_le {m d : ℕ} {P : Fin m → Polynomial F}
    (hdeg : ∀ j, (P j).natDegree ≤ d) (l : Fin m → F) :
    (foldedConstraint P l).natDegree ≤ d :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ =>
    (Polynomial.natDegree_C_mul_le _ _).trans (hdeg j)

theorem coeff_foldedConstraint {m : ℕ} (P : Fin m → Polynomial F) (l : Fin m → F) (d : ℕ) :
    (foldedConstraint P l).coeff d = ∑ j : Fin m, l j * (P j).coeff d := by
  simp only [foldedConstraint, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]

end FoldedRLC

section RLCSoundness

variable {F K S : Type} [Field F] [Fintype F]

/-- Conditional step (Round-2 + Round-3 interactive QuickSilver): given an adaptive `q`-query
adversary `M` outputting degree-`≤ d` constraint polynomials `P s : Fin m → Polynomial F`, and an
auxiliary Round-2 polynomial `Q s k l` of degree `≤ d` and acceptance predicate `ZKAccepts s k l`
whose cheating event `ZKAccepts s k l ∧ (Q s k l).coeff d = 0` has `distK`-probability at most
`ε_zk` whenever `(foldedConstraint (P s) l).coeff d ≠ 0`, joint Round-2+3 verification succeeds
with probability at most `q * δ_K + (1 / |F| + (1 - 1 / |F|) * (ε_zk + d / |C|))`. This models a
single-shot interactive step conditional on `hzk` and `hdegQ`; it does not verify how Round 2 binds
`Q` to `P` and `l`, nor does it model Fiat–Shamir soundness. -/
theorem toOuterMeasure_actV1_qs_of_zkBinding_le {C : Type} [Fintype K] [DecidableEq K]
    [DecidableEq F] [Fintype C] [Nonempty C] {m q d : ℕ} (ι : C ↪ F)
    (M : ProbOracleComp (fun _ : K => Fin m → F) S) (hbound : ProbOracleComp.IsQueryBounded M q)
    (distK : PMF K) {δ_K : ℝ≥0∞} (hdist : ∀ k₀, distK k₀ ≤ δ_K)
    (P : S → Fin m → Polynomial F)
    (Q : S → K → (Fin m → F) → Polynomial F) (hdegQ : ∀ s k l, (Q s k l).natDegree ≤ d)
    (a : S → K → (Fin m → F) → Fin d → F)
    (ZKAccepts : S → K → (Fin m → F) → Prop) [∀ s k l, Decidable (ZKAccepts s k l)]
    {ε_zk : ℝ≥0∞}
    (hzk : ∀ s : S, ∀ l : Fin m → F, (foldedConstraint (P s) l).coeff d ≠ 0 →
      distK.toOuterMeasure {k | ZKAccepts s k l ∧ (Q s k l).coeff d = 0} ≤ ε_zk) :
    (do
      let H ← PMF.uniformOfFintype (K → Fin m → F)
      let s ← OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle (fun k => PMF.pure (H k))) M
      let k ← distK
      let l := H k
      let c ← PMF.uniformOfFintype C
      return decide ((∃ j, (P s j).coeff d ≠ 0) ∧ ZKAccepts s k l ∧
        (Q s k l).eval (ι c) = qsPolySum d (a s k l) (ι c))).toOuterMeasure {true} ≤
      (q : ℝ≥0∞) * δ_K + ((Fintype.card F : ℝ≥0∞)⁻¹ +
        (1 - (Fintype.card F : ℝ≥0∞)⁻¹) * (ε_zk + (d : ℝ≥0∞) / (Fintype.card C : ℝ≥0∞))) := by
  classical
  let dU : K → PMF (Fin m → F) := fun _ => PMF.uniformOfFintype (Fin m → F)
  let body (s : S) (k : K) (l : Fin m → F) : PMF Bool := (PMF.uniformOfFintype C).bind fun c =>
    PMF.pure (decide ((∃ j, (P s j).coeff d ≠ 0) ∧ ZKAccepts s k l ∧
      (Q s k l).eval (ι c) = qsPolySum d (a s k l) (ι c)))
  have hlaw := run_interpret_answer_complete_prob dU M (fun _ => none)
  rw [← ofList_nil, ← run_interpret_memoize_prob dU M []] at hlaw
  replace hlaw := congrArg (·.bind fun sh : S × (K → Fin m → F) =>
    distK.bind fun k => body sh.1 k (sh.2 k)) hlaw.symm
  simp only [pmf_norm, ofList_nil, complete_empty, dU, PMF.pi_uniformOfFintype] at hlaw
  simp only [pmf_norm, PMF.toOuterMeasure_apply_singleton]
  rw [show ((PMF.uniformOfFintype (K → Fin m → F)).bind fun H => _) = _ from hlaw]
  refine PMF.bind_apply_le_on_support _ fun ⟨s, cache⟩ hsc => ?_
  rw [PMF.bind_comm, PMF.bind_apply]
  let T : Finset K := Finset.univ.filter fun k : K => (cache.lookup k).isSome = true
  have hT_card : T.card ≤ q := (card_filter_lookup_isSome_le cache).trans <| by
    simpa using (memoize_cache_bounds_prob dU M (fun _ => 0) q 0 hbound
      (ProbOracleComp.QueriesSatisfy.of_forall (fun _ => le_rfl) M) [] cache s hsc).1
  have hpt (k : K) : ((complete dU (ofList cache)).bind fun H => body s k (H k)) true ≤
      (if k ∈ T then 1 else 0) + ((PMF.uniformOfFintype (Fin m → F)).bind (body s k)) true := by
    by_cases hk : k ∈ T
    · exact (PMF.coe_le_one _ _).trans (by simp [hk])
    · change ((complete dU (ofList cache)).bind (body s k ∘ (· k))) true ≤ _
      rw [← PMF.bind_map, complete, PMF.pi_map_eval, ofList,
        of_not_not fun h => hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Option.isSome_iff_ne_none.mpr h⟩)]
      simp [dU]
  refine ((tsum_le_tsum fun k =>
    (mul_le_mul_right (hpt k) _).trans_eq (mul_add _ _ _)).trans_eq tsum_add).trans
    (add_le_add ?_ ?_)
  · rw [tsum_eq_sum (s := T) fun k hk => by simp [hk]]
    exact ((Finset.sum_le_sum fun k hk => by simpa [hk] using hdist k).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul])).trans (by gcongr)
  · rw [← PMF.bind_apply, ← PMF.toOuterMeasure_apply_singleton, PMF.bind_comm]
    by_cases hs : ∃ j, (P s j).coeff d ≠ 0
    · refine toOuterMeasure_uniform_linearBatch_le (fun j => (P s j).coeff d) hs _ {true}
        fun l hl => (PMF.toOuterMeasure_bind_failure_le distK _
          {k | ¬ (ZKAccepts s k l ∧ (Q s k l).coeff d = 0)} {true}
          ((d : ℝ≥0∞) / (Fintype.card C : ℝ≥0∞)) fun k _ hk => ?_).trans
          (add_le_add (by
            simpa only [Set.compl_ofPred, not_not] using
              hzk s l (by simpa only [coeff_foldedConstraint] using hl)) le_rfl)
      change ((PMF.uniformOfFintype C).map _).toOuterMeasure {true} ≤ _
      rw [PMF.toOuterMeasure_map_apply]
      by_cases hacc : ZKAccepts s k l
      · exact (MeasureTheory.measure_mono fun c hc => (of_decide_eq_true hc).right.right).trans
          (toOuterMeasure_qsCheck_le_of_embedding ι (hdegQ s k l)
            (fun hz => hk ⟨hacc, hz⟩) (a s k l))
      · simp [hacc]
    · simp [body, hs]

/-- Conditional step (domain-separated single-RO Round-2 + Round-3 interactive QuickSilver):
against a single shared random oracle `H : K_all → Fin m → F` accessed through disjoint embeddings
`ι₁ : K₁ ↪ K_all` (the ACT RLC slice, queried at most `q` times) and `ι₂ : K₂ ↪ K_all` (other
protocol slices, queried arbitrarily many times), any adversary `M` outputting `(P s)` with
Round-2 polynomial `Q s k l` and acceptance `ZKAccepts s k l` satisfies the same conditional bound
`q * δ_K + (1 / |F| + (1 - 1 / |F|) * (ε_zk + d / |C|))` under `hzk` and `hdegQ`. Models a
single-shot interactive step, not Fiat–Shamir soundness. -/
theorem toOuterMeasure_actV1_domainSeparated_qs_of_zkBinding_le {K_all K₁ K₂ C : Type}
    [Fintype K_all] [DecidableEq K_all] [DecidableEq F] [Fintype C] [Nonempty C]
    {m q d : ℕ} (ι₁ : K₁ ↪ K_all) (ι₂ : K₂ ↪ K_all)
    (hdisj : Disjoint (Set.range ι₁) (Set.range ι₂)) (ι : C ↪ F)
    (M : ProbOracleComp ((fun _ : K₁ => Fin m → F) ⊕ₒ (fun _ : K₂ => Fin m → F)) S)
    (hbound : OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0))) M q)
    (distK : PMF K₁) {δ_K : ℝ≥0∞} (hdist : ∀ k₀, distK k₀ ≤ δ_K)
    (P : S → Fin m → Polynomial F)
    (Q : S → K₁ → (Fin m → F) → Polynomial F) (hdegQ : ∀ s k l, (Q s k l).natDegree ≤ d)
    (a : S → K₁ → (Fin m → F) → Fin d → F)
    (ZKAccepts : S → K₁ → (Fin m → F) → Prop) [∀ s k l, Decidable (ZKAccepts s k l)]
    {ε_zk : ℝ≥0∞}
    (hzk : ∀ s : S, ∀ l : Fin m → F, (foldedConstraint (P s) l).coeff d ≠ 0 →
      distK.toOuterMeasure {k | ZKAccepts s k l ∧ (Q s k l).coeff d = 0} ≤ ε_zk) :
    (do
      let H ← PMF.uniformOfFintype (K_all → Fin m → F)
      let s ← OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle
          (OracleComp.sumHandler (fun k₁ => PMF.pure (H (ι₁ k₁)))
            (fun k₂ => PMF.pure (H (ι₂ k₂))))) M
      let k ← distK
      let l := H (ι₁ k)
      let c ← PMF.uniformOfFintype C
      return decide ((∃ j, (P s j).coeff d ≠ 0) ∧ ZKAccepts s k l ∧
        (Q s k l).eval (ι c) = qsPolySum d (a s k l) (ι c))).toOuterMeasure {true} ≤
      (q : ℝ≥0∞) * δ_K + ((Fintype.card F : ℝ≥0∞)⁻¹ +
        (1 - (Fintype.card F : ℝ≥0∞)⁻¹) * (ε_zk + (d : ℝ≥0∞) / (Fintype.card C : ℝ≥0∞))) := by
  classical
  let : Fintype K₁ := Fintype.ofInjective ι₁ ι₁.injective
  let : Fintype K₂ := Fintype.ofInjective ι₂ ι₂.injective
  let hH₂ (H₂ : K₂ → Fin m → F) := OracleComp.sumHandler
    (fun u : ℕ => OracleComp.query (spec := probOracleSpec (fun _ : K₁ => Fin m → F)) (.inl u))
    (OracleComp.sumHandler (fun k₁ => ProbOracleComp.query k₁) (fun k₂ => pure (H₂ k₂)))
  refine le_of_eq_of_le (congrArg (PMF.toOuterMeasure · {true}) ?_)
    (PMF.toOuterMeasure_bind_le (PMF.uniformOfFintype (K₂ → Fin m → F)) _ {true} fun H₂ =>
      toOuterMeasure_actV1_qs_of_zkBinding_le ι (OracleComp.interpret (hH₂ H₂) M)
        (OracleComp.IsCostBounded.interpret (fun
          | .inl u => OracleComp.IsCostBounded.query (Sum.inl u)
          | .inr (.inl k₁) => ProbOracleComp.IsQueryBounded.query k₁
          | .inr (.inr k₂) => OracleComp.IsCostBounded.pure (H₂ k₂) 0) hbound)
        distK hdist P Q hdegQ a ZKAccepts hzk)
  have hsp (Φ : (K₁ → Fin m → F) → (K₂ → Fin m → F) → PMF Bool) :
      ((PMF.uniformOfFintype (K_all → Fin m → F)).bind fun H =>
        Φ (fun k₁ => H (ι₁ k₁)) (fun k₂ => H (ι₂ k₂))) =
      (PMF.uniformOfFintype (K₂ → Fin m → F)).bind fun H₂ =>
        (PMF.uniformOfFintype (K₁ → Fin m → F)).bind fun H₁ => Φ H₁ H₂ := by
    simpa only [pmf_norm] using
      congrArg (·.bind fun p => Φ p.2 p.1) (uniform_split_of_disjoint_range ι₂ ι₁ hdisj.symm)
  simp only [pmf_norm]
  rw [← hsp]
  refine congrArg _ (funext fun H => congrArg (PMF.bind · _) ?_)
  rw [OracleComp.interpret_interpret]
  congr 1 with (u | k₁ | k₂) <;> simp [hH₂, OracleComp.sumHandler, ProbOracleComp.query]

/-- Single-shot interactive folded-polynomial ACT V1 Round-2 + Round-3 QuickSilver check:
instantiating Round 2's check directly with `Q := foldedConstraint (P s) l` eliminates `ZKAccepts`
and `ε_zk = 0`, bounding false-instance acceptance against an adaptive `q`-query adversary `M` by
`q * δ_K + (1 / |F| + (1 - 1 / |F|) * (d / |C|))`. Like `toOuterMeasure_actV1_qs_of_zkBinding_le`,
this models a single-shot interactive Round-2+3 step, not Fiat–Shamir soundness. -/
theorem toOuterMeasure_actV1_foldedQS_le {C : Type} [Fintype K] [DecidableEq K]
    [DecidableEq F] [Fintype C] [Nonempty C] {m q d : ℕ} (ι : C ↪ F)
    (M : ProbOracleComp (fun _ : K => Fin m → F) S) (hbound : ProbOracleComp.IsQueryBounded M q)
    (distK : PMF K) {δ_K : ℝ≥0∞} (hdist : ∀ k₀, distK k₀ ≤ δ_K)
    (P : S → Fin m → Polynomial F) (hdegP : ∀ s j, (P s j).natDegree ≤ d)
    (a : S → K → (Fin m → F) → Fin d → F) :
    (do
      let H ← PMF.uniformOfFintype (K → Fin m → F)
      let s ← OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle (fun k => PMF.pure (H k))) M
      let k ← distK
      let l := H k
      let c ← PMF.uniformOfFintype C
      return decide ((∃ j, (P s j).coeff d ≠ 0) ∧
        (foldedConstraint (P s) l).eval (ι c) = qsPolySum d (a s k l) (ι c))).toOuterMeasure
        {true} ≤
      (q : ℝ≥0∞) * δ_K + ((Fintype.card F : ℝ≥0∞)⁻¹ +
        (1 - (Fintype.card F : ℝ≥0∞)⁻¹) * ((d : ℝ≥0∞) / (Fintype.card C : ℝ≥0∞))) := by
  simpa only [true_and, zero_add] using
    toOuterMeasure_actV1_qs_of_zkBinding_le ι M hbound distK hdist P
      (fun s _ l => foldedConstraint (P s) l)
      (fun s _ l => natDegree_foldedConstraint_le (hdegP s) l)
      a (fun _ _ _ => True) (ε_zk := 0) fun _ _ hl => by simp [hl]

end RLCSoundness

end ACTV1RLC

end Cslib.Crypto.Protocols.VOLE
