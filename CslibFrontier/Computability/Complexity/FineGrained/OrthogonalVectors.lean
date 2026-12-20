/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.FineGrained.Exponents
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Tabulate
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealLog

/-!
# Williams's split-and-list transfer from Orthogonal Vectors to SAT

The split-and-list reduction of Williams [Williams2005] (`Cslib.Complexity.toOV`) splits the `n`
distinct variables of a formula with `m` clauses into halves of `⌊n / 2⌋` and `⌈n / 2⌉` variables.
To each assignment of a half it assigns the vector of length `m` whose coordinate `j` is `true`
when no literal of clause `j` on a variable of the half is satisfied
(`Cslib.Complexity.OV.clauseVector`). Two such vectors, one for each half, are orthogonal exactly
when every clause is satisfied by one of the two partial assignments, that is when together they
satisfy the formula. So the formula is satisfiable exactly when the instance `toOV φ`, of
`2 ^ ⌊n / 2⌋` and `2 ^ ⌈n / 2⌉` vectors of dimension `m`, is in `OV`
(`Cslib.Complexity.toOV_mem_OV_iff`).

The reduction writes its output of about `2 ^ ⌈n / 2⌉ m` bits within time `2 ^ ⌈n / 2⌉` times a
polynomial in the length of the encoded formula
(`Cslib.Complexity.exists_computableInO_toOV`). The vectors are streamed to the output one
at a time (`Turing.MultiTapeTM.ComputableInO.tabulate`, which wraps
`Turing.MultiTapeTM.ComputableInTimeAndSpace.iterate_unary_stream_sum`);
accumulating them in a list would cost time quadratic in the number of vectors. Then a decider
for `OV` within time `N ^ (2 - ε)` times a polynomial in the dimension, on `N` vectors, decides
unrestricted `SAT` within time `2 ^ ((1 - min ε 1 / 2) n)` times a polynomial, for `ε > 0`
(`Cslib.Complexity.DecidableInTimeO.decidableInExpTime_SAT`). Contrapositively, if unrestricted
`SAT` is not decidable at any exponential rate below `1`, the orthogonal vectors hypothesis holds
(`Cslib.Complexity.OVH_of_not_decidableInExpTime_SAT`).

The orthogonal vectors hypothesis is stated with a polynomial factor in the dimension. Its form for
dimension `c log N` is not proved here. Williams derives `OVH` from the strong exponential time
hypothesis, which concerns `k`-SAT for fixed widths `k`.
`Cslib.Complexity.CountingNativeEndpoint.not_SETH` refutes that hypothesis, so this module does
not state the implication from it. The premise of `OVH_of_not_decidableInExpTime_SAT`, about
unrestricted `SAT`, is not refuted, and the library neither proves nor refutes `OVH`.

## Main definitions

* `Cslib.Complexity.OV.clauseVector`, `Cslib.Complexity.OV.halfVectors`: the vectors of the
  assignments of a half of the variables.
* `Cslib.Complexity.toOV`: the split-and-list reduction.

## Main results

* `Cslib.Complexity.toOV_mem_OV_iff`: `toOV φ ∈ OV ↔ φ ∈ SAT`.
* `Cslib.Complexity.exists_computableInO_toOV`: the reduction runs within time
  `2 ^ ⌈n / 2⌉` times a polynomial.
* `Cslib.Complexity.DecidableInTimeO.decidableInExpTime_SAT`: a fast `OV` decider gives a fast
  `SAT` decider.
* `Cslib.Complexity.OVH_of_not_decidableInExpTime_SAT`: if unrestricted `SAT` is not decidable at
  any exponential rate `< 1`, then `OVH` holds.

## References

* [R. Williams, *A new algorithm for optimal 2-constraint satisfaction and its
  implications*][Williams2005]
-/

@[expose] public section

namespace Cslib.Complexity

open Cslib.Logic.PL Turing.MultiTapeTM

/-! ### Orthogonality -/

/-- Vectors indexed by the same list are orthogonal when no index is `true` in both. -/
theorem OV.orthogonal_map_map {γ : Type*} {l : List γ} {f g : γ → Bool} :
    OV.Orthogonal (l.map f) (l.map g) ↔ ∀ x ∈ l, f x = false ∨ g x = false :=
  ⟨fun h _ hx =>
    let ⟨j, hj, hx⟩ := List.getElem_of_mem hx
    by simpa [List.getD_eq_getElem?_getD, hj, hx] using h j,
   fun h j => by
    rcases lt_or_ge j l.length with hj | hj
    · simpa [List.getD_eq_getElem?_getD, hj] using h _ (List.getElem_mem hj)
    · exact Or.inl (by simp [List.getD_eq_getElem?_getD, hj])⟩

/-! ### The split-and-list reduction -/

namespace OV

/-- Whether the assignment numbered by `i` on the variables `vs` satisfies a literal of the clause
`c` on a variable of `vs`. -/
def satisfiesOn (vs : List ℕ) (i : ℕ) (c : Clause ℕ) : Bool :=
  c.any fun l => decide (l.1 ∈ vs) && bitsAssignment vs i l.1 == l.2

/-- The vector of the assignment numbered by `i` on the variables `vs`: coordinate `j` is `true`
when the assignment satisfies no literal of clause `j` of `φ` on a variable of `vs`. -/
def clauseVector (φ : CNF ℕ) (vs : List ℕ) (i : ℕ) : List Bool :=
  φ.map fun c => !satisfiesOn vs i c

/-- The vectors of the `2 ^ |vs|` assignments numbered on the variables `vs`. -/
def halfVectors (φ : CNF ℕ) (vs : List ℕ) : List (List Bool) :=
  (List.range (2 ^ vs.length)).map (clauseVector φ vs)

/-- The first `⌊n / 2⌋` of the `n` distinct variables. -/
def firstVars (φ : CNF ℕ) : List ℕ :=
  φ.distinctVars.take (φ.distinctVars.length / 2)

/-- The last `⌈n / 2⌉` of the `n` distinct variables. -/
def secondVars (φ : CNF ℕ) : List ℕ :=
  φ.distinctVars.drop (φ.distinctVars.length / 2)

end OV

/-- **The split-and-list reduction** [Williams2005]: the vectors of the assignments of the first
`⌊n / 2⌋` and of the last `⌈n / 2⌉` of the `n` distinct variables of a formula. -/
def toOV (φ : CNF ℕ) : OVInstance :=
  ⟨OV.halfVectors φ (OV.firstVars φ), OV.halfVectors φ (OV.secondVars φ)⟩

namespace OV

theorem satisfiesOn_eq_true_iff {vs : List ℕ} {i : ℕ} {c : Clause ℕ} :
    satisfiesOn vs i c = true ↔ ∃ l ∈ c, l.1 ∈ vs ∧ bitsAssignment vs i l.1 = l.2 := by
  simp [satisfiesOn]

theorem length_firstVars (φ : CNF ℕ) : (firstVars φ).length = φ.numVars / 2 := by
  simp only [firstVars, List.length_take, CNF.length_distinctVars]
  omega

theorem length_secondVars (φ : CNF ℕ) :
    (secondVars φ).length = φ.numVars - φ.numVars / 2 := by
  simp [secondVars, CNF.length_distinctVars]

theorem length_halfVectors (φ : CNF ℕ) (vs : List ℕ) :
    (halfVectors φ vs).length = 2 ^ vs.length := by
  simp [halfVectors]

theorem length_of_mem_halfVectors {φ : CNF ℕ} {vs : List ℕ} {v : List Bool}
    (hv : v ∈ halfVectors φ vs) : v.length = φ.length := by
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hv
  simp [clauseVector]

/-- **Orthogonal vectors are satisfying assignments.** For disjoint lists of variables `vs₁` and
`vs₂` covering the variables of `φ`, the vectors of the assignments numbered by `i₁` on `vs₁` and
by `i₂` on `vs₂` are orthogonal exactly when the two assignments together satisfy `φ`. -/
theorem orthogonal_clauseVector_iff {φ : CNF ℕ} {vs₁ vs₂ : List ℕ} (hdisj : vs₁.Disjoint vs₂)
    (hcover : ∀ v ∈ φ.vars, v ∈ vs₁ ∨ v ∈ vs₂) (i₁ i₂ : ℕ) :
    Orthogonal (clauseVector φ vs₁ i₁) (clauseVector φ vs₂ i₂) ↔
      φ.eval (fun v => if v ∈ vs₁ then bitsAssignment vs₁ i₁ v else bitsAssignment vs₂ i₂ v) =
        true := by
  rw [clauseVector, clauseVector, orthogonal_map_map, CNF.eval_eq_true_iff]
  refine forall₂_congr fun c hc => ?_
  simp only [Bool.not_eq_false', satisfiesOn_eq_true_iff, Clause.eval_eq_true_iff, ← exists_or,
    ← and_or_left]
  refine exists_congr fun l => and_congr_right fun hl => ?_
  by_cases hv : l.1 ∈ vs₁
  · simp [hv, show l.1 ∉ vs₂ from hdisj hv]
  · simp [hv, (hcover l.1 (CNF.mem_vars.mpr ⟨c, hc, l.2, hl⟩)).resolve_left hv]

end OV

/-- **The split-and-list reduction is correct** [Williams2005]: `toOV φ ∈ OV ↔ φ ∈ SAT`. -/
theorem toOV_mem_OV_iff (φ : CNF ℕ) : toOV φ ∈ OV ↔ φ ∈ SAT := by
  set vs := φ.distinctVars
  set h := vs.length / 2
  have hdisj : (vs.take h).Disjoint (vs.drop h) :=
    List.disjoint_of_nodup_append ((List.take_append_drop h vs).symm ▸ φ.nodup_distinctVars)
  have hcover : ∀ v ∈ φ.vars, v ∈ vs.take h ∨ v ∈ vs.drop h := fun v hv =>
    List.mem_append.mp ((List.take_append_drop h vs).symm ▸ CNF.mem_distinctVars.mpr hv)
  simp only [toOV, OV, OV.halfVectors, Set.mem_ofPred_eq, List.mem_map, List.mem_range,
    exists_exists_and_eq_and, mem_SAT]
  refine ⟨fun ⟨i₁, _, i₂, _, ho⟩ => ⟨_, (OV.orthogonal_clauseVector_iff hdisj hcover i₁ i₂).mp ho⟩,
    fun ⟨σ, hσ⟩ => ?_⟩
  obtain ⟨i₁, hi₁, h₁⟩ := exists_lt_two_pow_bitsAssignment_eq (vs := vs.take h) σ
  obtain ⟨i₂, hi₂, h₂⟩ := exists_lt_two_pow_bitsAssignment_eq (vs := vs.drop h) σ
  refine ⟨i₁, hi₁, i₂, hi₂, (OV.orthogonal_clauseVector_iff hdisj hcover i₁ i₂).mpr <|
    (CNF.eval_congr fun v hv => ?_).trans hσ⟩
  split_ifs with hv₁
  · exact h₁ v hv₁
  · exact h₂ v ((hcover v hv).resolve_left hv₁)

/-! ### Sizes -/

theorem length_toOV_left (φ : CNF ℕ) : (toOV φ).left.length = 2 ^ (φ.numVars / 2) := by
  rw [toOV, OV.length_halfVectors, OV.length_firstVars]

theorem length_toOV_right (φ : CNF ℕ) :
    (toOV φ).right.length = 2 ^ (φ.numVars - φ.numVars / 2) := by
  rw [toOV, OV.length_halfVectors, OV.length_secondVars]

/-- The dimension is at most a bound on the lengths of all vectors. -/
theorem OV.dim_le {p : OVInstance} {b : ℕ}
    (h : ∀ v ∈ p.left ++ p.right, v.length ≤ b) : OV.dim p ≤ b :=
  listMax_le h

/-- The vectors of `toOV φ` have one coordinate for each clause. -/
theorem OV.dim_toOV_le (φ : CNF ℕ) : OV.dim (toOV φ) ≤ φ.length :=
  OV.dim_le fun v hv => by
    rcases List.mem_append.mp hv with hv | hv <;>
      exact (OV.length_of_mem_halfVectors hv).le

/-! ### Running time -/

namespace OV

/-- The states of the stream of vectors: a formula, a list of variables, and the number of the
next assignment. -/
abbrev StreamState : Type := (CNF ℕ × List ℕ) × ℕ

/-- Stream states encoded as framed tuples. -/
abbrev encStreamState : StreamState ↪ List Bool := encProd (encProd encCNF (encList encNat)) encNat

open ComputableInPolyTime in
/-- Computing the vector of a numbered assignment is polynomial-time. -/
theorem computableInPolyTime_clauseVector :
    ComputableInPolyTime (fun s : StreamState => clauseVector s.1.1 s.1.2 s.2)
      encStreamState encBits := by
  have : ComputableInPolyTime Nat.bits encNat encBits := of_eq fun _ => rfl
  simp only [clauseVector, satisfiesOn, bitsAssignment_eq_getD, ← List.idxOf_lt_length_iff]
  polytime

/-- **Streaming the vectors of a half of the variables**: the vectors of the `2 ^ |half φ|`
assignments numbered on `half φ`, each wrapped by `wrap`, followed by `fin`, are written within
time `2 ^ |half φ|` times a polynomial in the length of the encoded formula. -/
theorem exists_computableInO_stream {half : CNF ℕ → List ℕ}
    (hhalf : ComputableInPolyTime half encCNF (encList encNat))
    (hlen : ∀ φ, (half φ).length ≤ (encCNF φ).length)
    {wrap : List Bool → List Bool} (hwrap : ComputableInPolyTime wrap encBits encBits)
    (fin : List Bool) :
    ∃ e,
      ComputableInOWithOutput (fun φ => ((halfVectors φ (half φ)).map wrap).flatten ++ fin) encCNF
      encBits (fun φ => 2 ^ (half φ).length * ((encCNF φ).length + 1) ^ e)
      fun φ => 2 ^ (half φ).length * ((encCNF φ).length + 1) ^ e := by
  -- the stream, by `ComputableInO.tabulate`, within `O((k + 1) (B x + 1) ^ D)` for `k` rounds
  obtain ⟨D, c, hc⟩ := ComputableInO.tabulate (encP := encProd encCNF (encList encNat))
    (hwrap.comp computableInPolyTime_clauseVector) fin
  set B : StreamState × ℕ → ℕ := fun x =>
    (encProd encCNF (encList encNat) x.1.1).length + Nat.size (x.1.2 + x.2)
  have hstream : ComputableInOWithOutput (fun x : StreamState × ℕ =>
      ((List.range x.2).map fun i => wrap (clauseVector x.1.1.1 x.1.1.2 (x.1.2 + i))).flatten ++
        fin)
      (encProd encStreamState encUnary) encBits (fun x => (x.2 + 1) * (B x + 1) ^ D)
      fun x => (x.2 + 1) * (B x + 1) ^ D :=
    (ComputableInO.with_output_bound
      ⟨c, hc.mono (fun _ => le_rfl) fun x => Nat.mul_le_mul_left c <|
        Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (Nat.succ_pos x.2)) 1⟩
      ⟨c, hc.length_le⟩).of_enc_eq fun x => by simp [List.flatMap_def, encBits_apply]
  -- the start of the stream: the state and the number of rounds in unary
  obtain ⟨d₀, _, hp₀⟩ := (show ComputableInPolyTime (fun φ : CNF ℕ => ((φ, half φ), 0))
    encCNF encStreamState by fun_prop).exists_degree
  obtain ⟨d₁, _, hp₁⟩ := ((ComputableInPolyTime.length_list encNat).comp hhalf).exists_degree
  have h := hstream.comp (hp₀.inO.prod (ComputableInOWithOutput.unary_two_pow.comp hp₁.inO))
  -- the bounds
  obtain ⟨cv, dv, hV⟩ := hhalf.polyBounded_length.exists_le
  let Bb : CNF ℕ → ℕ := fun φ => (cv + 4) * ((encCNF φ).length + 1) ^ (dv + 1)
  have hBb (φ : CNF ℕ) : B (((φ, half φ), 0), 2 ^ (half φ).length) ≤ Bb φ := by
    have hsz : Nat.size (2 ^ (half φ).length) = (half φ).length + 1 :=
      (Nat.size_eq_bits_len _).symm.trans (length_encNat_two_pow _)
    simp only [B, Bb, length_encProd, Nat.zero_add, hsz]
    nlinarith [hV φ, hlen φ, Nat.le_self_pow (by omega : dv + 1 ≠ 0) ((encCNF φ).length + 1),
      Nat.pow_le_pow_right (by omega : 0 < (encCNF φ).length + 1) (by omega : dv ≤ dv + 1)]
  obtain ⟨c, e, hT⟩ := exists_le_mul_two_pow_of_polyBounded
    (size := fun φ : CNF ℕ => (encCNF φ).length) (μ := fun φ => (half φ).length)
    (P := fun φ => (Bb φ + 1) ^ D + (encCNF φ).length + 1)
    (Q := fun φ => ((encCNF φ).length + 1) ^ d₀ + ((encCNF φ).length + 1) ^ d₁)
    (by growth_poly) (by growth_poly) fun _ => le_rfl
  refine ⟨e, (h.mono c (fun φ => ?_) fun φ => ?_).of_enc_eq
      fun φ => by simp [halfVectors, Function.comp_def]⟩ <;>
  · refine le_trans ?_ ((hT φ).trans ?_)
    · dsimp only [Function.comp_apply]
      have := Nat.mul_le_mul_left (2 ^ (half φ).length + 1)
        (Nat.pow_le_pow_left (Nat.add_le_add_right (hBb φ) 1) D)
      have := Nat.mul_le_mul (Nat.add_le_add_right (hlen φ) 1) (Nat.le_succ (2 ^ (half φ).length))
      have := Nat.le_mul_of_pos_left (2 ^ (half φ).length) (Nat.succ_pos (half φ).length)
      linarith
    · rw [mul_add, ← mul_assoc]
      exact Nat.le_add_right _ _

theorem computableInPolyTime_firstVars :
    ComputableInPolyTime firstVars encCNF (encList encNat) := by
  polytime [firstVars]

theorem computableInPolyTime_secondVars :
    ComputableInPolyTime secondVars encCNF (encList encNat) := by
  polytime [secondVars]

theorem length_firstVars_le (φ : CNF ℕ) : (firstVars φ).length ≤ (encCNF φ).length := by
  rw [length_firstVars]
  exact (Nat.div_le_self _ _).trans (φ.numVars_le_length_vars.trans (SAT.length_vars_le φ))

theorem length_secondVars_le (φ : CNF ℕ) : (secondVars φ).length ≤ (encCNF φ).length := by
  rw [length_secondVars]
  exact (Nat.sub_le _ _).trans (φ.numVars_le_length_vars.trans (SAT.length_vars_le φ))

end OV

open ComputableInPolyTime in
/-- **The split-and-list reduction is fast**: it writes its output within time `2 ^ ⌈n / 2⌉` times
a polynomial in the length of the encoded formula, on formulas with `n` variables. -/
theorem exists_computableInO_toOV : ∃ e, ComputableInOWithOutput toOV encCNF encOV
    (fun φ => 2 ^ (φ.numVars - φ.numVars / 2) * ((encCNF φ).length + 1) ^ e)
    fun φ => 2 ^ (φ.numVars - φ.numVars / 2) * ((encCNF φ).length + 1) ^ e := by
  obtain ⟨e₁, h₁⟩ := OV.exists_computableInO_stream OV.computableInPolyTime_firstVars
    OV.length_firstVars_le
    (wrap := fun v => ((Cslib.Encoding.delimit v).map fun b => [true, b]).flatten)
    (by fun_prop) [false]
  obtain ⟨e₂, h₂⟩ := OV.exists_computableInO_stream OV.computableInPolyTime_secondVars
    OV.length_secondVars_le (wrap := Cslib.Encoding.delimit) (bitsFrame encBits) []
  have h := h₁.append h₂ (g := toOV) (encOut := encOV) fun φ => by
    simp only [toOV, encOV_apply, encOVFields, encProd_apply, encList, Function.Embedding.coeFn_mk,
      encBits_apply, List.append_nil, Turing.MultiTapeTM.delimit_eq,
      List.flatMap_def, List.map_flatten, List.flatten_flatten, List.map_map]
    rfl
  refine ⟨e₁ + e₂, h.mono 2 (fun φ => ?_) fun φ => ?_⟩ <;>
  · simp only [OV.length_firstVars, OV.length_secondVars, mul_add, two_mul]
    refine le_trans ?_ (Nat.le_add_right _ _)
    gcongr <;> omega


/-! ### Williams' theorem -/

/-- **Williams' theorem** [Williams2005]: a decider for `OV` within time `N ^ (2 - ε)` times a
polynomial in the dimension, on instances of `N` vectors, gives a decider for `SAT` within time
`2 ^ ((1 - ε / 2) n)` times a polynomial in the length of the encoded formula, on formulas with `n`
variables, for `0 < ε ≤ 1`; for `ε > 1` it gives the exponent `1 / 2` of the reduction. -/
theorem DecidableInTimeO.decidableInExpTime_SAT {ε : ℝ} (hε : 0 < ε) {e : ℕ}
    (h : DecidableInTimeO OV encOV
      fun p => ((p.left.length + p.right.length : ℕ) : ℝ) ^ (2 - ε) * (OV.dim p + 1) ^ e) :
    DecidableInExpTime SAT encCNF CNF.numVars (1 - min ε 1 / 2) := by
  obtain ⟨g, t, c, hg, hgOV, ht⟩ := h.exists_computableInO
  obtain ⟨E, hred⟩ := exists_computableInO_toOV
  refine DecidableInExpTime.of_computableInO (hg.comp hred)
    (fun φ => (toOV_mem_OV_iff φ).symm.trans (hgOV _)) (3 + 9 * c) (E + e) fun φ => ?_
  set ε₀ := min ε 1
  have hε₀ : 0 < ε₀ := lt_min hε one_pos
  have hε₁ : ε₀ ≤ 1 := min_le_right ε 1
  have hL : (1 : ℝ) ≤ ((encCNF φ).length : ℝ) + 1 := by cast_linarith
  set X : ℝ := 2 ^ ((1 - ε₀ / 2) * φ.numVars)
  have hX : (1 : ℝ) ≤ X := Real.one_le_rpow one_le_two (by cast_nlinarith)
  have hh₂ : ((φ.numVars - φ.numVars / 2 : ℕ) : ℝ) ≤ (φ.numVars + 1) / 2 := by
    cast_linarith [show 2 * (φ.numVars - φ.numVars / 2) ≤ φ.numVars + 1 by omega]
  have hT₁ : (2 : ℝ) ^ (φ.numVars - φ.numVars / 2) * (((encCNF φ).length : ℝ) + 1) ^ E ≤
      2 * X * (((encCNF φ).length : ℝ) + 1) ^ (E + e) := by
    gcongr
    · real_log [X]
    · exact Nat.le_add_right E e
  set N := (toOV φ).left.length + (toOV φ).right.length
  have hN : N ≤ 2 * 2 ^ (φ.numVars - φ.numVars / 2) := by
    simp only [N, length_toOV_left, length_toOV_right, two_mul]
    gcongr
    omega
  have hpowN : (N : ℝ) ^ (2 - ε) ≤ 8 * X := by
    calc (N : ℝ) ^ (2 - ε) ≤ (N : ℝ) ^ (2 - ε₀) :=
          Real.rpow_le_rpow_of_exponent_le
            (by
              simp only [N, length_toOV_left]
              exact_mod_cast Nat.one_le_two_pow.trans (Nat.le_add_right _ _))
            (by linarith [min_le_left ε 1])
      _ ≤ (2 * (2 : ℝ) ^ (φ.numVars - φ.numVars / 2)) ^ (2 - ε₀) := by
          gcongr
          · linarith
          · exact_mod_cast hN
      _ ≤ 8 * X := by real_log [X]
  have hdim : ((OV.dim (toOV φ) : ℝ) + 1) ^ e ≤ (((encCNF φ).length : ℝ) + 1) ^ (E + e) := by
    refine le_trans ?_ (pow_le_pow_right₀ hL (Nat.le_add_left e E))
    gcongr
    exact_mod_cast (OV.dim_toOV_le φ).trans
      (length_le_length_encList (encList (encProd encNat encBool)) φ)
  have hT₂ : (t (toOV φ) : ℝ) ≤ c * (8 * X * (((encCNF φ).length : ℝ) + 1) ^ (E + e)) + c :=
    (ht (toOV φ)).trans (by gcongr)
  cast_nlinarith [one_le_mul_of_one_le_of_one_le hX (one_le_pow₀ (n := E + e) hL)]

/-- If unrestricted `SAT` is not decidable at any exponential rate strictly below `1`, then the
orthogonal vectors hypothesis `OVH` holds [Williams2005]. -/
theorem OVH_of_not_decidableInExpTime_SAT
    (hSAT : ∀ δ : ℝ, δ < 1 → ¬DecidableInExpTime SAT encCNF CNF.numVars δ) : OVH :=
  fun _ hε _ hOV => hSAT _ (by linarith [lt_min hε one_pos]) (hOV.decidableInExpTime_SAT hε)

end Cslib.Complexity
