/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Aviv Bar Natan
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.GridSum
public import CslibFrontier.Computability.Circuit.Arithmetic.Border
public import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Interpreter.ApproxScales
public import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Interpreter.BaseChange
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Interpreter.ApproxAccel
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Cuts.Iterate
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Interpreter.LowDegProg
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Uni.Automaton

/-!
# Accelerators from small circuits

Lemma K.3 of [AnthropicVPVNP2026] (p. 56): there are `B₀`, `C`, `v₀` such that for `v ≥ v₀` and
`a` with `(lg v) ^ (C a) ≤ v`, a circuit with at most `v ^ a` nodes for the member `G.poly m`,
`m ≥ v ^ B₀`, of a family `G` complete for grid sums gives an accelerator of size `v ^ (C (a + 1))`
at the scale `v` (`Contracting.exists_hasAcc_of_computedWithin`). The paper states it for the
permanent, which is complete for grid sums when `2 ≠ 0` (`gridComplete_permFamily`); its proof
notes that it holds for every such family.

The proof follows the paper (p. 57). The value of the universal automaton
(`Uni.exists_universal_automaton`) on words of fewer than `n = v ^ (H - 32) + 1` letters is a
clause sum `Φ` of the code of the word (`Tape.runVal_eq_domainClauseSum`), made one-hot
(`domainClauseSum_eq_clauseSumWith`), restricted to codes (`Tape.domainClauseSum_codeLits`) and
with the input bits as variables (`clauseSum_withInputs`). As a monomial extension it has degree
at most `n`, and at the indicator assignment of a word it takes the value of that word, since no
other code lies below the code of a word
(`Cslib.ForMathlib.MvPolynomial.eval_indicator_monomialExtension`,
`Tape.eq_wordCode`). It has at most `1600 B ^ 9` literals, so it is an affine projection of
`G.poly m` (`GridComplete.isAffineProjection_clauseSum`, Corollary E.2). The letters other than the
two of the words of instances are set to `0` (`Tape.letterSubst`), and Lemma K.2 (`lem_lowdeg`)
with `d = n` turns the circuit into the accelerator.

The same construction applies to approximating circuits, as in the proof of Theorem N.5: their
constants are truncated to Laurent polynomials in `ε`
(`ApproximatedWithin.exists_laurentPolynomial`), and the program of Lemma K.2 over `F[ε, ε⁻¹]`
gives values in `pv z + ε F[ε]` (`Interpreter.orderGE_sum_coeff_sub`), an approximate accelerator
(`Contracting.exists_hasAccA_of_approximatedWithin`).

## Main results

* `Contracting.exists_hasAcc_of_computedWithin`: Lemma K.3, for every family complete for grid
  sums.
* `Contracting.exists_hasAccA_of_approximatedWithin`: the same for approximating circuits and
  approximate accelerators.

## References

* [Anthropic, *VP ≠ VNP over every field*, paper and Lean formalization][AnthropicVPVNP2026],
  Definition K.1 (p. 55), Lemma K.3 (p. 56) and its proof (p. 57); modules `Paper.CircuitPhi`
  (`lem_circuit_phi`) and `Paper.Circuit`; Appendix N (Theorem N.5) of the paper, module
  `Paper.ApproxScales` (`lem_circuit_approx`)
-/

public section

namespace Cslib.Circuits.Arithmetic.Separation.Contracting

open Finset MvPolynomial Tape Interpreter
open Cslib.ForMathlib.MvPolynomial (line coeff_line sum_coeff_line_eq_eval
  totalDegree_monomialExtension_le eval_indicator_monomialExtension)

section ClauseSum

variable {F : Type} [Field F] {S Γ Q : Type} [Fintype S] [DecidableEq S] [Fintype Γ]
  [DecidableEq Γ] [Fintype Q] [DecidableEq Q] {t N : ℕ}

/-- The clauses of `Φ`: those of the runs and of the codes, made one-hot, and one for every input
bit. -/
private noncomputable abbrev phiLits (i e : Q) :=
  withInputs (oneHotLits (Sum.elim
    (runLits (Γ := Γ) (S := S) (n := 1) (t := t) (M := N + t + 1) (N := N) i e) codeLits))

omit [DecidableEq Γ] [DecidableEq Q] in
/-- Every clause of `Φ` has a literal. -/
private theorem phiLits_ne_nil (i e : Q) (κ) :
    phiLits (Γ := Γ) (S := S) (t := t) (N := N) i e κ ≠ [] := by
  rcases κ with ((((r | r) | r) | d | p) | b)
  · simp [withInputs, oneHotLits, runLits, stepLits]
  · rcases r <;> simp [withInputs, oneHotLits, runLits, ruleLits]
  · rcases r <;> simp [withInputs, oneHotLits, codeLits]
  · have : Nonempty Q := ⟨i⟩
    rcases d <;> simp [withInputs, oneHotLits]
  · simp [withInputs, oneHotLits]
  · simp [withInputs]

omit [DecidableEq Γ] [DecidableEq Q] in
/-- The clauses of `Φ` have at most `1600 B ^ 9` literals. -/
private theorem sum_length_phiLits_le (i e : Q) {B : ℕ}
    (hB : t + N + Fintype.card Q + Fintype.card S + Fintype.card Γ + 2 ≤ B) :
    ∑ κ, (phiLits (Γ := Γ) (S := S) (t := t) (N := N) i e κ).length ≤ 1600 * B ^ 9 := by
  have hE := card_sigma_dom_le (Γ := Γ) (S := S) (Q := Q) (n := 1) (t := t) (M := N + t + 1)
    (B := B) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hlen : ∀ κ, (phiLits (Γ := Γ) (S := S) (t := t) (N := N) i e κ).length ≤
      9 * B ^ 3 + B + 3 := by
    rintro ((((r | r) | r) | d | p) | b)
    · simp [withInputs, oneHotLits, runLits, stepLits]
    · rcases r <;> simp only [withInputs, runLits, Sum.elim_inl, oneHotLits, Sum.elim_inr,
        ruleLits] <;> (try split_ifs) <;> simp only [List.length_cons, List.length_nil] <;> omega
    · rcases r with ⟨p, y, y'⟩ | p
      · simp [withInputs, oneHotLits, codeLits]
      · have := card_filter_le (univ : Finset (Fin N)) (· < p)
        simp only [card_univ, Fintype.card_fin] at this
        simp only [withInputs, Sum.elim_inl, oneHotLits, Sum.elim_inr, codeLits,
          List.length_append, List.length_map, length_toList, card_univ, Fintype.card_option]
        omega
    · have := (Fintype.card_le_of_injective (Sigma.mk d) sigma_mk_injective).trans hE
      simp only [withInputs, oneHotLits, Sum.elim_inl, List.length_map, length_toList, card_univ]
      omega
    · simp [withInputs, oneHotLits]
    · simp [withInputs]
  refine (sum_le_card_nsmul _ _ _ fun κ _ => hlen κ).trans ?_
  rw [smul_eq_mul, card_univ]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option,
    Fintype.card_congr (CodeRule.equivSum Γ N)]
  have h1 := RunStep.card_le (Γ := Γ) (S := S) (Q := Q) (n := 1) (t := t) (B := B)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have h2 := RunRule.card_le (Γ := Γ) (S := S) (n := 1) (t := t) (M := N + t + 1) (B := B)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have h3 := RunVar.card_le (S := S) (n := 1) (t := t) (M := N + t + 1) (B := B)
    (by omega) (by omega) (by omega) (by omega)
  have h4 : N * ((Fintype.card Γ + 1) * (Fintype.card Γ + 1)) + N ≤ B ^ 3 + B :=
    calc _ ≤ B * (B * B) + B := by gcongr <;> omega
      _ = B ^ 3 + B := by ring
  have h5 : N * (Fintype.card Γ + 1) ≤ B ^ 2 :=
    calc _ ≤ B * B := by gcongr <;> omega
      _ = B ^ 2 := by ring
  have h6 : Fintype.card (Σ d : RunVar S 1 t (N + t + 1), d.Dom Γ Q) *
      Fintype.card (Σ d : RunVar S 1 t (N + t + 1), d.Dom Γ Q) ≤ 81 * B ^ 6 :=
    (Nat.mul_le_mul hE hE).trans_eq (by ring)
  have hB : 1 ≤ B := by omega
  have p : ∀ k ≤ 6, B ^ k ≤ B ^ 6 := fun k hk => Nat.pow_le_pow_right hB hk
  have : B ^ 5 ≤ B ^ 6 ∧ B ^ 3 ≤ B ^ 6 ∧ B ^ 2 ≤ B ^ 6 ∧
      1 ≤ B ^ 3 ∧ B ≤ B ^ 3 ∧ B ≤ B ^ 6 :=
    ⟨p 5 (Nat.le_succ 5), p 3 (Nat.le_add_left 3 3), p 2 (Nat.le_add_left 2 4),
      Nat.one_le_pow 3 B hB, Nat.le_self_pow (Nat.succ_ne_zero 2) B,
      Nat.le_self_pow (Nat.succ_ne_zero 5) B⟩
  refine (Nat.mul_le_mul (n₂ := 119 * B ^ 6) (m₂ := 13 * B ^ 3) (by omega) (by omega)).trans ?_
  ring_nf
  omega

/-- **The clause sum `Φ`** (proof of Lemma K.3, p. 57). Let `mu` be an automaton with one input
over a field, and `G` a family complete for grid sums with blow-up `κ`. For `t` steps, `N` places,
`B ≥ t + N + |Q| + |S| + |Γ| + 2` and `m ≥ κ 1600 B ^ 9` there is an affine projection `Φ` of
`G.poly m` of degree at most `N` whose value at the code of every word `w` with `|w| < N` is the
value of the automaton on `w` in `t` steps. -/
private theorem exists_isAffineProjection_runVal {G : PolynomialFamily F} {κ : ℕ}
    (hG : GridComplete G κ) (mu : Letter S Unit Γ → Matrix Q Q F) (i e : Q) {B m : ℕ}
    (hB : t + N + Fintype.card Q + Fintype.card S + Fintype.card Γ + 2 ≤ B)
    (hm : κ * (1600 * B ^ 9) ≤ m) :
    ∃ Φ : MvPolynomial (Fin N × Option Γ) F, IsAffineProjection Φ (G.poly m) ∧
      Φ.totalDegree ≤ N ∧ ∀ w : List Γ, w.length + 1 ≤ N →
        eval (fun b => if wordCode N w b then 1 else 0) Φ = runVal mu i e t fun _ => w := by
  let φ : Fin 1 ≃ Unit := Equiv.ofUnique _ _
  let mu' := fun a => mu (Letter.congr S Γ φ a)
  let R := runLits (Γ := Γ) (S := S) (n := 1) (t := t) (M := N + t + 1) (N := N) i e
  let W₀ := runWeights (t := t) (M := N + t + 1) mu'
  let W := Sum.elim W₀ (codeWeights : CodeRule Γ N → F)
  have hf (x) : clauseSumWith (oneHotLits (Sum.elim R codeLits)) (oneHotWeights W) x =
      if IsWordCode x then domainClauseSum R W₀ x else 0 := by
    rw [← domainClauseSum_eq_clauseSumWith, domainClauseSum_codeLits]
  refine ⟨clauseSum (phiLits i e) (inputWeights (oneHotWeights W)),
    hG.isAffineProjection_clauseSum _ (phiLits_ne_nil i e)
      (fun | .inl b => ⟨.inr b, _, List.mem_singleton_self _, rfl⟩
           | .inr ⟨d, y⟩ => ⟨.inl (.inr (.inl d)), (.inr ⟨d, y⟩, false),
               by simp [withInputs, oneHotLits], rfl⟩)
      _ (fun | .inl _ => .inr ⟨_, rfl⟩ | .inr b => .inl ⟨b, rfl⟩)
      ((Nat.mul_le_mul_left κ (sum_length_phiLits_le i e hB)).trans hm), ?_, fun w hw => ?_⟩
  · rw [clauseSum_withInputs]
    exact totalDegree_monomialExtension_le _ fun x hx =>
      card_ones_le ((ite_ne_right_iff.mp ((hf x).symm.trans_ne hx)).1)
  · rw [clauseSum_withInputs, eval_indicator_monomialExtension, sum_eq_single (wordCode N w)]
    · have hc : Tape.code N (fun _ : Fin 1 => w) = wordCode N w :=
        funext fun ⟨_, _⟩ => by simp [Tape.code, wordCode, wordOf]
      rw [hf, ite_eq_left (isWordCode_wordCode w), ← hc, runVal_eq_domainClauseSum _ i e _
        (by omega) (by rw [length_wordOf_ofFn]; simpa using hw)]
      exact runVal_congr φ mu i e t fun _ => w
    · exact fun x hx hne =>
        (hf x).trans (ite_eq_right fun h => hne (eq_wordCode h (mem_filter.1 hx).2))
    · exact fun h => absurd (mem_filter.2 ⟨mem_univ _, fun _ => id⟩) h

end ClauseSum

variable {A : Type} [CommRing A] {θ : List Bool → A}

/-- **The clause sum with its letters named by bits** (proof of Lemma K.3, p. 57). For `v ≥ v₀`,
`m ≥ v ^ (27 H + 19)` and `n = v ^ (H - 32) + 1` there is a polynomial `Ψ` in the bits of `n`
letters, an affine projection of an affine projection of `G.poly m`, of degree at most `n`, whose
value at the code of every plain instance `z` of size at most `v ^ (H - 32)` is `pv z`. -/
private theorem exists_letterProjection (hθ : (Function.support θ).Finite) {H : ℕ}
    (hH : 32 ≤ H) (κ : ℕ) :
    ∃ v₀ : ℕ, ∀ (F : Type) [Field F] [Algebra A F] (G : PolynomialFamily F), GridComplete G κ →
      ∀ v, v₀ ≤ v → ∀ m, v ^ (27 * H + 19) ≤ m →
        ∃ (σ : Type) (Φ : MvPolynomial σ F)
          (Ψ : MvPolynomial (Fin (v ^ (H - 32) + 1) × Option Bool) F),
          IsAffineProjection Φ (G.poly m) ∧ IsAffineProjection Ψ Φ ∧
          Ψ.totalDegree ≤ v ^ (H - 32) + 1 ∧ ∀ z : Tree, z.size ≤ v ^ (H - 32) → Plain θ (v ^ H) z →
            eval (codeB F (v ^ (H - 32) + 1) (tbits z)) Ψ = algebraMap A F (pv θ z) := by
  obtain ⟨S, Γ, Q, _, _, _, _, _, _, mu, i, e, bt, Cu, hbt, huni⟩ :=
    Uni.exists_universal_automaton θ hθ
  refine ⟨1600 * κ + 8 * Cu + Fintype.card Q + Fintype.card S + Fintype.card Γ + 10000,
    fun F _ _ G hG v hv m hm => ?_⟩
  set n := v ^ (H - 32) + 1 with hn
  have hv1 : 1 ≤ v := by omega
  have hYH : v ^ (H - 32) ≤ v ^ H := Nat.pow_le_pow_right hv1 (by omega)
  have hvH : v ≤ v ^ H := Nat.le_self_pow (by omega) v
  obtain ⟨Φ, hΦ, hdeg, hval⟩ := exists_isAffineProjection_runVal hG
    (fun a => (mu a).map (algebraMap A F)) i e (t := v ^ (3 * H + 1)) (N := n)
    (B := v ^ (3 * H + 2)) (by
      have : v ^ (H - 32) ≤ v ^ (3 * H + 1) := Nat.pow_le_pow_right hv1 (by omega)
      have : v ≤ v ^ (3 * H + 1) := Nat.le_self_pow (by omega) v
      have : 3 * v ^ (3 * H + 1) ≤ v * v ^ (3 * H + 1) := Nat.mul_le_mul_right _ (by omega)
      rw [pow_succ' v (3 * H + 1)]
      omega) (calc
      κ * (1600 * (v ^ (3 * H + 2)) ^ 9) = 1600 * κ * v ^ (27 * H + 18) := by ring
      _ ≤ v * v ^ (27 * H + 18) := Nat.mul_le_mul_right _ (by omega)
      _ = v ^ (27 * H + 19) := by ring
      _ ≤ m := hm)
  refine ⟨_, Φ, aeval (letterSubst F bt n) Φ, hΦ, ⟨_, isAffine_letterSubst bt n, rfl⟩,
    (Cslib.ForMathlib.MvPolynomial.totalDegree_aeval_le
      (fun b => (isAffine_letterSubst bt n b).totalDegree_le) Φ).trans hdeg, fun z hz hpl => ?_⟩
  have hcode : codeB F n (tbits z) = fun b => if wordCode n (tbits z) b then 1 else 0 :=
    funext fun b => by simp [codeB, wordCode]
  rw [hcode, eval_aeval_letterSubst hbt, hval _ (by rw [List.length_map, length_tbits]; omega),
    runVal_map, huni _ z _ hpl]
  have hlg : lg (z.size + v ^ H) ≤ z.size + v ^ H := Nat.log_lt_self 2 (by omega)
  calc Cu * (z.size + v ^ H) * lg (z.size + v ^ H) ^ 2
      ≤ Cu * (2 * v ^ H) * (2 * v ^ H) ^ 2 := by gcongr <;> omega
    _ = 8 * Cu * v ^ (3 * H) := by ring
    _ ≤ v * v ^ (3 * H) := Nat.mul_le_mul_right _ (by omega)
    _ = v ^ (3 * H + 1) := by ring

/-- The sizes of the program of Lemma K.2 at the scale `v` (proof of Lemma K.3, p. 57): with
`M = lg X` bits, `X = v ^ (a + H + 1)`, its trie, its code and the names of its constants fit an
accelerator of size `X ^ 8 ≤ v ^ (8 (H + 1) (a + 1))`. -/
private theorem lowDegree_size_le {nds ht sz H v a c M : ℕ}
    (hH : 32 ≤ H) (hv : 10000 ≤ v) (hM : lg (v ^ (a + H + 1)) = M) (hMv : (3 * c + 6000) * M ≤ v)
    (hnds : nds ≤ 2 ^ (3 * M + 1) + 2 ^ (M + M + 3) + 3) (hht : ht ≤ 3 * M + M + 4)
    (hsize : sz ≤ c * (M + M + 1) + 2 * (v ^ (H - 32) + 1 + 1)) :
    nds ≤ v ^ (8 * (H + 1) * (a + 1)) ∧ sz ≤ v ^ (8 * (H + 1) * (a + 1)) ∧
      ht ≤ lg (max (v ^ H) (v ^ (8 * (H + 1) * (a + 1)))) ^ 2 := by
  set X := v ^ (a + H + 1)
  have hvX : v ^ (H + 1) ≤ X := Nat.pow_le_pow_right (by omega) (by omega)
  have hvX' : v ≤ X := (Nat.le_self_pow (by omega) v).trans hvX
  have hM5 : 5 ≤ M := hM ▸ le_lg_of_two_pow_le (k := 4) (by omega)
  have hX8 : X ^ 8 ≤ v ^ (8 * (H + 1) * (a + 1)) :=
    (pow_mul v (a + H + 1) 8).symm.le.trans (Nat.pow_le_pow_right (by omega) (by nlinarith))
  refine ⟨?_, ?_, ?_⟩
  · have h2M : 2 ^ M ≤ 2 * X := by
      have := hM ▸ two_pow_lg_le (n := X) (by omega)
      rw [← Nat.sub_add_cancel (show 1 ≤ M by omega), pow_succ]
      omega
    have hX2 : X ^ 2 ≤ X ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
    have hX3 : 1 ≤ X ^ 3 := Nat.one_le_pow 3 X (by omega)
    calc nds ≤ 2 * (2 ^ M) ^ 3 + 8 * (2 ^ M) ^ 2 + 3 := hnds.trans_eq (by ring)
      _ ≤ 2 * (2 * X) ^ 3 + 8 * (2 * X) ^ 2 + 3 := by gcongr
      _ ≤ X ^ 4 := by nlinarith
      _ ≤ X ^ 8 := Nat.pow_le_pow_right (by omega) (by decide)
      _ ≤ _ := hX8
  · have hvH : v ^ (H - 32) ≤ v ^ H := Nat.pow_le_pow_right (by omega) (by omega)
    have hv1 : v ≤ v ^ H := Nat.le_self_pow (by omega) v
    calc sz ≤ v * v ^ H := by nlinarith
      _ ≤ X ^ 8 := ((pow_succ' v H).symm.le.trans hvX).trans (Nat.le_self_pow (by decide) X)
      _ ≤ _ := hX8
  · calc ht ≤ 8 * (M - 1) + 1 := by omega
      _ ≤ lg (X ^ 8) := hM ▸ le_lg_pow (by omega)
      _ ≤ lg (max (v ^ H) (v ^ (8 * (H + 1) * (a + 1)))) := lg_mono (hX8.trans (le_max_right _ _))
      _ ≤ _ := Nat.le_self_pow (by decide) _

/-- **The program of Lemma K.2 at the scale `v`** (proof of Lemma K.3, p. 57). For `v ≥ v₀` and
`a ≤ lg v`, a polynomial `Ψ` over any commutative `A`-algebra `R` in the bits of
`n = v ^ (H - 32) + 1` letters that is computed within `25 v ^ a` nodes gives a program whose value
on every instance of size at most `v ^ (H - 32)` is the sum of the parts of degree at most `n` of
`Ψ` along the code of the instance, within the time and sizes of an accelerator of size
`v ^ (8 (H + 1) (a + 1))`. -/
private theorem exists_lowDegree_program {H : ℕ} (hH : 32 ≤ H) :
    ∃ v₀ : ℕ, ∀ v, v₀ ≤ v → ∀ a, a ≤ lg v → ∀ (R : Type) [CommRing R] [Algebra A R]
      (Ψ : MvPolynomial (Fin (v ^ (H - 32) + 1) × Option Bool) R),
      ComputedWithin Ψ (5 * (5 * v ^ a)) → ∃ (K : KT R) (D : Tree),
        K.nds ≤ v ^ (8 * (H + 1) * (a + 1)) ∧ D.size ≤ v ^ (8 * (H + 1) * (a + 1)) ∧
        K.ht ≤ lg (max (v ^ H) (v ^ (8 * (H + 1) * (a + 1)))) ^ 2 ∧
        ∀ z : Tree, z.size ≤ v ^ (H - 32) →
          (Hl θ (Fm.ofTree D) z ∧ ∀ r ∈ evl θ (Fm.ofTree D) z,
            r.cost ≤ v ^ (H - 16) ∧ ∀ q ∈ r.bill, K.InB 1 q) ∧
          val K.lk (evl θ (Fm.ofTree D) z) = ∑ i ∈ range (v ^ (H - 32) + 1 + 1),
            (line (codeB R (v ^ (H - 32) + 1) (tbits z)) Ψ).coeff i := by
  obtain ⟨c, hc⟩ := lem_lowdeg
  obtain ⟨l₀, hl₀⟩ := poly_lg ((3 * c + 6000) * (H + 2)) 2
  refine ⟨l₀ + 10000, fun v hv a haL R _ _ Ψ hΨ => ?_⟩
  set X := v ^ (a + H + 1)
  set M := lg X
  have hl1 : 1 ≤ lg v := by simp [lg]
  have hMv : (3 * c + 6000) * M ≤ v :=
    calc (3 * c + 6000) * M ≤ (3 * c + 6000) * ((H + 2) * lg v * lg v) :=
          Nat.mul_le_mul_left _
            ((lg_pow_le (by omega)).trans (Nat.mul_le_mul_right _ (by nlinarith)))
      _ = (3 * c + 6000) * (H + 2) * lg v ^ 2 := by ring
      _ ≤ v := hl₀ v (by omega)
  have hXM : X < 2 ^ M := lt_two_pow_lg X
  obtain ⟨K, D, hnds, hht, hsize, hrun⟩ :=
    hc R M M (v ^ (H - 32) + 1) (v ^ (H - 32) + 1) (5 * (5 * v ^ a)) Ψ hΨ
      ((Nat.mul_assoc 5 5 (v ^ a)).symm.le.trans
        ((Nat.mul_le_mul_right _ (show 5 * 5 ≤ v by omega)).trans
          ((pow_succ' v a).symm.le.trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans
            hXM.le))))
      ((Nat.pow_lt_pow_right (by omega) (show H - 32 < H by omega)).trans_le
        ((Nat.pow_le_pow_right (by omega) (by omega)).trans hXM.le))
  obtain ⟨h1, h2, h3⟩ := lowDegree_size_le hH (by omega) rfl hMv hnds hht hsize
  refine ⟨K, D, h1, h2, h3, fun z hz => ⟨?_, ?_⟩⟩
  · obtain ⟨hl, hr, -⟩ := hrun A θ z (by omega)
    refine ⟨hl, fun r hr' => ⟨(hr r hr').1.trans ?_, (hr r hr').2⟩⟩
    have hY : 1 ≤ v ^ (H - 32) := Nat.one_le_pow _ _ (by omega)
    have hMv' : 6000 * M ≤ v := (Nat.mul_le_mul_right _ (by omega)).trans hMv
    calc _ ≤ (v ^ (H - 32) + 1 + z.size + 4) * v := by nlinarith
      _ ≤ v * v ^ (H - 32) * v := Nat.mul_le_mul_right v (by nlinarith)
      _ = v ^ (H - 32 + 2) := by ring
      _ ≤ v ^ (H - 16) := Nat.pow_le_pow_right (by omega) (by omega)
  · rw [(hrun A θ z (by omega)).2.2]
    exact sum_congr rfl fun i _ => (coeff_line _ Ψ i).symm

/-- **Accelerators from small circuits** (Lemma K.3 of [AnthropicVPVNP2026], p. 56). Let `θ` have
finite support and `H ≥ 32`. For every `κ` there are `B₀ > 0`, `C` and `v₀` such that for every
field `F` that is an `A`-algebra and every family `G` over `F` complete for grid sums with blow-up
`κ`: if `v ≥ v₀`, `(lg v) ^ (C a) ≤ v`, `m ≥ v ^ B₀` and `G.poly m` is computed within `v ^ a`
nodes, then `F` has an accelerator of size `v ^ (C (a + 1))` at the scale `v`. -/
theorem exists_hasAcc_of_computedWithin (hθ : (Function.support θ).Finite) {H : ℕ}
    (hH : 32 ≤ H) (κ : ℕ) :
    ∃ B₀ C v₀ : ℕ, 0 < B₀ ∧ ∀ (F : Type) [Field F] [Algebra A F] (G : PolynomialFamily F),
      GridComplete G κ → ∀ v, v₀ ≤ v → ∀ a, lg v ^ (C * a) ≤ v → ∀ m, v ^ B₀ ≤ m →
        ComputedWithin (G.poly m) (v ^ a) → HasAcc θ F H v (v ^ (C * (a + 1))) := by
  obtain ⟨v₁, hproj⟩ := exists_letterProjection (θ := θ) hθ hH κ
  obtain ⟨v₂, hprog⟩ := exists_lowDegree_program (θ := θ) hH
  refine ⟨27 * H + 19, 8 * (H + 1), v₁ + v₂ + 4, by omega,
    fun F _ _ G hG v hv a ha m hm hcomp => ?_⟩
  obtain ⟨σ, Φ, Ψ, hΦ, hΨ, hdeg, hval⟩ := hproj F G hG v (by omega) m hm
  obtain ⟨K, D, hnds, hsize, hht, hrun⟩ := hprog v (by omega) a
    ((Nat.le_mul_of_pos_left a (by omega)).trans (le_lg_of_lg_pow_le (by omega) ha)) F Ψ
    ((hcomp.of_isAffineProjection hΦ).of_isAffineProjection hΨ)
  refine ⟨K, 1, D, ⟨fun z hz => (hrun z hz).1, fun z hz hpl => ?_⟩, hnds, hsize, hht,
    Nat.one_le_pow _ _ (by simp [lg])⟩
  rw [(hrun z hz).2, ← hval z hz hpl]
  exact sum_coeff_line_eq_eval _ _ hdeg (Nat.lt_succ_self _)

/-- **Approximate accelerators from small approximating circuits** (proof of Theorem N.5 of
[AnthropicVPVNP2026], Lemma K.3 for approximating circuits). With the constants of
`exists_hasAcc_of_computedWithin`: if `G.poly m` is approximated within `v ^ a` nodes, then `F` has
an approximate accelerator of size `v ^ (C (a + 1))` at the scale `v`. The output `Ψ + ε g` of the
circuit may have a large degree, but the program gives its part of degree at most `n`, which is `Ψ`
plus `ε` times that part of `g` (`Interpreter.orderGE_sum_coeff_sub`). -/
theorem exists_hasAccA_of_approximatedWithin (hθ : (Function.support θ).Finite) {H : ℕ}
    (hH : 32 ≤ H) (κ : ℕ) :
    ∃ B₀ C v₀ : ℕ, 0 < B₀ ∧ ∀ (F : Type) [Field F] [Algebra A F] (G : PolynomialFamily F),
      GridComplete G κ → ∀ v, v₀ ≤ v → ∀ a, lg v ^ (C * a) ≤ v → ∀ m, v ^ B₀ ≤ m →
        ApproximatedWithin (G.poly m) (v ^ a) → HasAccA θ F H v (v ^ (C * (a + 1))) := by
  obtain ⟨v₁, hproj⟩ := exists_letterProjection (θ := θ) hθ hH κ
  obtain ⟨v₂, hprog⟩ := exists_lowDegree_program (θ := θ) hH
  refine ⟨27 * H + 19, 8 * (H + 1), v₁ + v₂ + 4, by omega,
    fun F _ _ G hG v hv a ha m hm happ => ?_⟩
  obtain ⟨σ, Φ, Ψ, hΦ, hΨ, hdeg, hval⟩ := hproj F G hG v (by omega) m hm
  obtain ⟨P, hP, hPΨ⟩ :=
    ((happ.of_isAffineProjection hΦ).of_isAffineProjection hΨ).exists_laurentPolynomial
  obtain ⟨K, D, hnds, hsize, hht, hrun⟩ := hprog v (by omega) a
    ((Nat.le_mul_of_pos_left a (by omega)).trans (le_lg_of_lg_pow_le (by omega) ha)) _ P hP
  refine ⟨K, 1, D, ⟨fun z hz => (hrun z hz).1, fun z hz hpl => ?_⟩, hnds, hsize, hht,
    Nat.one_le_pow _ _ (by simp [lg])⟩
  rw [(hrun z hz).2]
  refine orderGE_sum_coeff_sub (fun d i hi => ?_) hdeg (Nat.lt_succ_self _) _ _ (hval z hz hpl)
  have := hPΨ d i hi
  rwa [coeff_map, RingTheory.LaurentSeries.coeff_ofLaurentPolynomial] at this

end Cslib.Circuits.Arithmetic.Separation.Contracting
