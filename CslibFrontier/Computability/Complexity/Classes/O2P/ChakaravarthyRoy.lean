/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Complexity.Classes.O2P
public import CslibFrontier.Computability.Complexity.Classes.PH
public import CslibFrontier.Computability.Complexity.Problems.SAT

import CslibFrontier.Computability.Complexity.Classes.PH.KarpLipton
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Foundations.Combinatorics.Lautemann
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Chakaravarthy–Roy theorems: `BPP ⊆ O₂P` and `NP ⊆ P/poly ↔ PH = O₂P ↔ SAT ∈ O₂P`

Venkatesan T. Chakaravarthy and Sambuddha Roy ([ChakaravarthyRoy2006]) sharpened both the
Karp–Lipton theorem (`PH = Σ₂`) and the Cai–Sengupta theorem (`PH = S₂P`) to an exact
biconditional with oblivious symmetric alternation `O₂P`:

* **`SigmaP_two_subset_O2P_of_SAT`**: under `SAT ∈ P/poly`, every problem in `Σ₂` (for any
  instance encoding `enc`) lies in `O₂P`. The proof constructs a self-proving 3-circuit oblivious
  verifier on bit strings (`(C₁, C₂)` for the YES prover and `C₃` for the NO prover, with `C₃`
  catching any cheating `C₁`) and transfers to arbitrary encodings via a polynomial-time machine
  replay reduction.
* **`PH_eq_O2P_of_SAT`**: under `SAT ∈ P/poly`, `PH enc = O2P enc` for every encoding `enc`.
* **`NP_subset_PPolyOn_iff_PH_eq_O2P`**: `NP encBits ⊆ PPolyOn encBits ↔ PH encBits = O2P encBits`.
* **`SAT_mem_PPolyOn_iff_SAT_mem_O2P`**: `SAT ∈ PPolyOn encCNF ↔ SAT ∈ O2P encCNF`.
* **`BPP_subset_O2P`**: `BPP enc ⊆ O2P enc` for every instance encoding `enc`
  ([GajulapalliLiVolkovich2024], Section 1.1.2, p. 23:3, footnote 4, and Section 2.1, Definition
  10, p. 23:9; historically introduced in [ChakaravarthyRoy2006]), proved by amplifying the error
  exponent and taking simultaneous Lautemann shift covers and refuting challenge tuples over all
  `≤ 2 ^ n` encoded inputs of length `n`.

## Main results

* `Cslib.Complexity.SigmaP_two_subset_O2P_of_SAT`: `SAT ∈ P/poly ⇒ Σ₂ ⊆ O₂P`.
* `Cslib.Complexity.PH_eq_O2P_of_SAT`: `SAT ∈ P/poly ⇒ PH = O₂P`.
* `Cslib.Complexity.NP_subset_PPolyOn_iff_PH_eq_O2P`: `NP ⊆ P/poly ↔ PH = O₂P`.
* `Cslib.Complexity.SAT_mem_PPolyOn_iff_SAT_mem_O2P`: `SAT ∈ P/poly ↔ SAT ∈ O₂P`.
* `Cslib.Complexity.BPP_subset_O2P`: `BPP ⊆ O₂P`.

## References

* [V. T. Chakaravarthy and S. Roy, *Oblivious Symmetric Alternation*][ChakaravarthyRoy2006]
* [K. Gajulapalli, Z. Li, and I. Volkovich, *Oblivious Complexity Classes Revisited: Lower Bounds
  and Hierarchies*, Section 1.1.2 (p. 23:3, footnote 4) and Section 2.1 Definition 10
  (p. 23:9)][GajulapalliLiVolkovich2024]
* [R. M. Karp and R. J. Lipton, *Some connections between nonuniform and uniform complexity
  classes*][KarpLipton1980]
* [J.-Y. Cai, *$S_2^p \subseteq \mathrm{ZPP}^{\mathrm{NP}}$*][Cai2007]
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL Circuits Circuits.Boolean _root_.Turing _root_.Turing.MultiTapeTM
  ComputableInPolyTime

variable {α : Type} {enc : α ↪ List Bool}

/-! ### Self-proving 3-circuit oblivious verifier on bit strings -/

section BitStrings

/-- Run `SAT.search` on formula `φ` using advice circuits `w` (size `S.eval n`, width `W.eval n`)
and check the resulting assignment with `SAT.verifier`. -/
private def satAdviceCheck (S W : Polynomial ℕ) (n : ℕ) (w : List Bool) (φ : CNF ℕ) : Bool :=
  SAT.verifier (φ, SAT.search (fun ψ => evalAdvice (S.eval n) (W.eval n) w (encCNF ψ)) φ)

private theorem computableInPolyTime_satAdviceCheck {γ : Type} {encIn : γ ↪ List Bool}
    (S W : Polynomial ℕ) {n : γ → ℕ} {w : γ → List Bool} {φ : γ → CNF ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hw : ComputableInPolyTime w encIn encBits)
    (hφ : ComputableInPolyTime φ encIn encCNF) :
    ComputableInPolyTime (fun a => satAdviceCheck S W (n a) (w a) (φ a)) encIn encBool := by
  unfold satAdviceCheck
  have hD : ComputableInPolyTime (fun p : γ × CNF ℕ =>
      evalAdvice (S.eval (n p.1)) (W.eval (n p.1)) (w p.1) (encCNF p.2))
      (encProd encIn encCNF) encBool :=
    computableInPolyTime_evalAdvice_eval S W (by polytime) (by polytime)
      ((ComputableInPolyTime.of_eq (f := encCNF) (encOut := encBits) fun _ => rfl).comp
        (ComputableInPolyTime.snd encIn encCNF))
  exact SAT.computableInPolyTime_verifier.comp (hφ.prod (SAT.computableInPolyTime_search hD hφ))

/-- Self-verifying `NP` advice checker from `SAT ∈ P/poly`: any `B ∈ NP encγ` admits a
polynomial-time Cook–Levin reduction `f : γ → CNF ℕ` and oblivious SAT-search advice `α n` (of
length `P.eval n`) whose self-checking wrapper `satAdviceCheck S W n C (f a)` is always sound
(`= true → a ∈ B`) and complete for `C = α n` whenever `(encγ a).length ≤ L.eval n`. -/
private theorem exists_satAdviceChecker_of_mem_NP {γ : Type} {encγ : γ ↪ List Bool}
    {B : Set γ} (hSAT : SAT ∈ PPolyOn encCNF) (hB : B ∈ NP encγ) (L : Polynomial ℕ) :
    ∃ (S W P : Polynomial ℕ) (f : γ → CNF ℕ) (α : ℕ → List Bool),
      ComputableInPolyTime f encγ encCNF ∧
      (∀ n, (α n).length = P.eval n) ∧
      (∀ n C a, satAdviceCheck S W n C (f a) = true → a ∈ B) ∧
      (∀ n a, (encγ a).length ≤ L.eval n → (satAdviceCheck S W n (α n) (f a) = true ↔ a ∈ B)) := by
  obtain ⟨L_sat, hL_sat, hSAT_iff⟩ := hSAT
  obtain ⟨f, hf, hf_iff⟩ := CookLevin.SAT_npHard _ _ hB
  obtain ⟨c, d, hf_len⟩ := hf.polyBounded_length.exists_le
  let F : Polynomial ℕ := Polynomial.C c * (L + 1) ^ d
  let N : Polynomial ℕ := F + (F + 1) * (8 * F + 11)
  obtain ⟨S, W, P, α, hlen_α, -, heval_α⟩ := PPoly.exists_evalAdvice hL_sat N
  have hsound (n : ℕ) (C : List Bool) (a : γ) (h : satAdviceCheck S W n C (f a) = true) :
      a ∈ B := (hf_iff a).2 ⟨_, h⟩
  refine ⟨S, W, P, f, α, hf, hlen_α, hsound, fun n a ha => ⟨hsound n (α n) a, fun hmem => ?_⟩⟩
  have hF : (encCNF (f a)).length ≤ F.eval n :=
    (hf_len a).trans (by
      simpa only [F, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_one] using
        Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right ha 1) d))
  have hN : N.eval n = SAT.queryBound (F.eval n) := by
    simp [N, SAT.queryBound, Polynomial.eval_add, Polynomial.eval_mul]
  refine SAT.verifier_search (fun ψ hψ => ?_) ((hf_iff a).1 hmem)
  exact (heval_α n (encCNF ψ) (hN ▸ hψ.trans (SAT.queryBound_mono hF))).trans (hSAT_iff ψ).symm

/-- The cheating-circuit predicate `B₃` for `check1` lies in `NP` over
`encProd encUnary encBits`. -/
private theorem mem_NP_cheatCircuit {p₁ p₂ : Polynomial ℕ} {V : List Bool × List Bool → Bool}
    (hV : ComputableInPolyTime V (encProd encBits encBits) encBool)
    {check1 : List Bool → List Bool → List Bool → Bool}
    (hchk1 : ∀ {γ : Type} {e : γ ↪ List Bool} {x c u : γ → List Bool},
      ComputableInPolyTime x e encBits → ComputableInPolyTime c e encBits →
      ComputableInPolyTime u e encBits →
      ComputableInPolyTime (fun a => check1 (x a) (c a) (u a)) e encBool) :
    ({q : ℕ × List Bool |
      ∃ (x u v : List Bool), x.length = q.1 ∧ u.length = p₁.eval q.1 ∧ v.length = p₂.eval q.1 ∧
        V (x, u ++ v) = false ∧ check1 x q.2 u = false} : Set (ℕ × List Bool)) ∈
      NP (encProd encUnary encBits) := by
  let P_wit : Polynomial ℕ := 2 * Polynomial.X + 1 + p₁ + p₂
  let chk : (ℕ × List Bool) × (List Bool × List Bool) → Bool := fun p =>
    let n := p.1.1; let x := p.2.1; let uv := p.2.2
    decide (x.length = n) && decide (uv.length = p₁.eval n + p₂.eval n) &&
      !V (x, uv) && !check1 x p.1.2 (uv.take (p₁.eval n))
  have hchk : ComputableInPolyTime chk
      (encProd (encProd encUnary encBits) (encProd encBits encBits)) encBool := by
    have h1 : ComputableInPolyTime (fun p : (ℕ × List Bool) × (List Bool × List Bool) =>
        check1 p.2.1 p.1.2 (p.2.2.take (p₁.eval p.1.1)))
        (encProd (encProd encUnary encBits) (encProd encBits encBits)) encBool :=
      hchk1 (by polytime) (by polytime) (by polytime)
    polytime
  refine mem_NP_of_check (p := P_wit) (Decoder.bits.pair Decoder.bits) hchk
    (fun ⟨n, C₁⟩ ⟨x, uv⟩ h => ?_) (fun ⟨n, C₁⟩ ⟨x, u, v, hx, hu, hv, hVf, h1f⟩ => ?_)
  · simp only [chk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨hx, huv⟩, hVf⟩, h1f⟩ := h
    exact ⟨x, uv.take (p₁.eval n), uv.drop (p₁.eval n), hx,
      by dsimp only; rw [List.length_take, huv]; omega,
      by dsimp only; rw [List.length_drop, huv]; omega,
      by simpa [List.take_append_drop] using hVf, h1f⟩
  · refine ⟨(x, u ++ v), by simp [chk, hx, hu, hv, hVf, h1f, List.take_left' hu], ?_⟩
    have hn : n ≤ (encProd encUnary encBits (n, C₁)).length := by enc_len
    have h1 : 2 * n + 1 + p₁.eval n + p₂.eval n ≤
        P_wit.eval (encProd encUnary encBits (n, C₁)).length :=
      (by simp [P_wit] : 2 * n + 1 + p₁.eval n + p₂.eval n = P_wit.eval n).le.trans
        (P_wit.eval_mono hn)
    enc_len [hx, hu, hv] at h1 ⊢

/-- Core Chakaravarthy–Roy collapse on bit strings: `SAT ∈ P/poly ⇒ Σ₂ encBits ⊆ O₂P encBits`. -/
private theorem SigmaP_two_encBits_subset_O2P_of_SAT (hSAT : SAT ∈ PPolyOn encCNF) :
    SigmaP 2 encBits ⊆ O2P encBits := by
  rintro A ⟨ps, V, hlen, hV, hA⟩
  obtain ⟨p₁, p₂, rfl⟩ := List.length_eq_two.1 hlen
  have hA_iff (x : List Bool) :
      x ∈ A ↔ ∃ u : List Bool, u.length = p₁.eval x.length ∧
        ∀ v : List Bool, v.length = p₂.eval x.length → V (x, u ++ v) = true := by
    simpa only [List.map_cons, List.map_nil, alternation_true_cons, alternation_false_cons,
      alternation_nil, List.append_nil, encBits_apply] using hA x
  have hB₁_NP : ({p : List Bool × List Bool |
      ∃ v : List Bool, v.length = p₂.eval p.1.length ∧ V (p.1, p.2 ++ v) = false}) ∈
      NP (encProd encBits encBits) := by
    convert mem_NP_setOf_exists_append (enc := encBits) (by polytime : ComputableInPolyTime
      (fun p => !V p) (encProd encBits encBits) encBool) p₂ using 1
    ext ⟨x, u⟩
    simp only [Set.mem_ofPred_eq, encBits_apply, Bool.not_eq_true']
  have hmk_pt {S W : Polynomial ℕ} {f : List Bool × List Bool → CNF ℕ}
      (hf : ComputableInPolyTime f (encProd encBits encBits) encCNF)
      {γ : Type} {e : γ ↪ List Bool} {x c u : γ → List Bool}
      (hx : ComputableInPolyTime x e encBits) (hc : ComputableInPolyTime c e encBits)
      (hu : ComputableInPolyTime u e encBits) :
      ComputableInPolyTime (fun a => satAdviceCheck S W (x a).length (c a) (f (x a, u a)))
        e encBool :=
    computableInPolyTime_satAdviceCheck S W (by polytime) hc (hf.comp (hx.prod hu))
  obtain ⟨S₁, W₁, P₁, f₁, α₁, hf₁, hlen_α₁, hchk1_s, hchk1_c⟩ :=
    exists_satAdviceChecker_of_mem_NP hSAT hB₁_NP (2 * Polynomial.X + 1 + p₁)
  let check1 (x C₁ u : List Bool) : Bool := satAdviceCheck S₁ W₁ x.length C₁ (f₁ (x, u))
  have hB₂_NP : ({p : List Bool × List Bool |
      ∃ u : List Bool, u.length = p₁.eval p.1.length ∧ check1 p.1 p.2 u = false}) ∈
      NP (encProd encBits encBits) := by
    have hchk : ComputableInPolyTime (fun q : (List Bool × List Bool) × List Bool =>
        check1 q.1.1 q.1.2 q.2) (encProd (encProd encBits encBits) encBits) encBool :=
      hmk_pt hf₁ (by polytime) (by polytime) (by polytime)
    refine mem_NP_of_check (p := p₁) Decoder.bits
      (by polytime : ComputableInPolyTime (fun q : (List Bool × List Bool) × List Bool =>
        decide (q.2.length = p₁.eval q.1.1.length) && !check1 q.1.1 q.1.2 q.2) _ encBool)
      (fun ⟨x, C₁⟩ u h => by
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
        exact ⟨u, h.1, h.2⟩)
      (fun ⟨x, C₁⟩ ⟨u, hu, h⟩ =>
        ⟨u, by simp [hu, h], hu.le.trans (p₁.eval_mono (by enc_len))⟩)
  obtain ⟨S₂, W₂, P₂, f₂, α₂, hf₂, hlen_α₂, hchk2_s, hchk2_c⟩ :=
    exists_satAdviceChecker_of_mem_NP hSAT hB₂_NP (2 * Polynomial.X + 1 + P₁)
  let check2 (x C₁ C₂ : List Bool) : Bool := satAdviceCheck S₂ W₂ x.length C₂ (f₂ (x, C₁))
  obtain ⟨S₃, W₃, P₃, f₃, α₃, hf₃, hlen_α₃, hchk3_s, hchk3_c⟩ :=
    exists_satAdviceChecker_of_mem_NP hSAT
      (mem_NP_cheatCircuit (p₁ := p₁) (p₂ := p₂) (check1 := check1) hV
        fun hx hc hu => hmk_pt hf₁ hx hc hu)
      (2 * Polynomial.X + 1 + P₁)
  let check3 (n : ℕ) (C₁ C₃ : List Bool) : Bool := satAdviceCheck S₃ W₃ n C₃ (f₃ (n, C₁))
  let V_O2P : List Bool × List Bool → Bool := fun p =>
    let n := p.1.length
    let C₁ := p.2.take (P₁.eval n)
    let C₂ := (p.2.drop (P₁.eval n)).take (P₂.eval n)
    let C₃ := p.2.drop (P₁.eval n + P₂.eval n)
    if check3 n C₁ C₃ then false else check2 p.1 C₁ C₂
  have hV_O2P : ComputableInPolyTime V_O2P (encProd encBits encBits) encBool :=
    ComputableInPolyTime.ite'
      (computableInPolyTime_satAdviceCheck S₃ W₃ (by polytime) (by polytime)
        (hf₃.comp ((by polytime : ComputableInPolyTime (fun p : List Bool × List Bool => p.1.length)
          (encProd encBits encBits) encUnary).prod (by polytime))))
      (ComputableInPolyTime.const false)
      (hmk_pt hf₂ (by polytime) (by polytime) (by polytime))
  refine ⟨P₁ + P₂, P₃, V_O2P, hV_O2P, fun n => ?_⟩
  have hylen : (α₁ n ++ α₂ n).length = (P₁ + P₂).eval n := by
    simp only [List.length_append, hlen_α₁, hlen_α₂, Polynomial.eval_add]
  refine ⟨α₁ n ++ α₂ n, α₃ n, hylen, hlen_α₃ n, fun x hx => ?_⟩
  rw [encBits_apply] at hx
  refine ⟨fun hmem z' _ => ?_, fun hnot y' hy' => ?_⟩
  · have h3f : check3 n (α₁ n) z' = false := Bool.eq_false_iff.2 fun ht => by
      obtain ⟨x', u, v, hx', hu, hv, hVf, h1f⟩ := hchk3_s _ _ _ ht
      dsimp only at hx' hu hv
      have h1t : check1 x' (α₁ n) u = true := by
        rw [← hx']
        exact (hchk1_c x'.length (x', u) (by simp [hx', hu])).2 ⟨v, hx' ▸ hv, hVf⟩
      exact Bool.false_ne_true (h1f.symm.trans h1t)
    obtain ⟨u, hu, hVu⟩ := (hA_iff x).1 hmem
    have h2t : check2 x (α₁ n) (α₂ n) = true :=
      hx ▸ (hchk2_c x.length (x, α₁ x.length) (by simp [hlen_α₁])).2
        ⟨u, hu, Bool.eq_false_iff.2 fun ht =>
          let ⟨v, hv, hVf⟩ := hchk1_s _ _ _ ht; Bool.false_ne_true (hVf.symm.trans (hVu v hv))⟩
    dsimp only [V_O2P]
    rw [hx,
      List.drop_left' (by simp [hlen_α₁, hlen_α₂] : (α₁ n ++ α₂ n).length = P₁.eval n + P₂.eval n),
      List.append_assoc, List.take_left' (hlen_α₁ n), List.drop_left' (hlen_α₁ n),
      List.take_left' (hlen_α₂ n), h3f, h2t]
    rfl
  · dsimp only [V_O2P]
    rw [hx, List.drop_left' (by simpa [Polynomial.eval_add] using hy')]
    set C₁ := (y' ++ α₃ n).take (P₁.eval n)
    by_cases h2t : check2 x C₁ (((y' ++ α₃ n).drop (P₁.eval n)).take (P₂.eval n)) = true
    · have hC₁ : C₁.length = P₁.eval n := List.length_take_of_le (by
        rw [List.length_append, hy', Polynomial.eval_add]
        omega)
      obtain ⟨u, hu, h1f⟩ := hchk2_s _ _ _ h2t
      obtain ⟨v, hv, hVf⟩ :
          ∃ v : List Bool, v.length = p₂.eval x.length ∧ V (x, u ++ v) = false := by
        by_contra hall
        exact hnot ((hA_iff x).2 ⟨u, hu, fun v hv =>
          Bool.eq_true_of_not_eq_false fun hVf => hall ⟨v, hv, hVf⟩⟩)
      have h3t : check3 n C₁ (α₃ n) = true :=
        hx ▸ (hchk3_c x.length (x.length, C₁) (by simp [hx, hC₁])).2
          ⟨x, u, v, rfl, hu, hv, hVf, h1f⟩
      simp only [h3t, ↓reduceIte]
    · cases check3 n C₁ (α₃ n) <;> simp [Bool.eq_false_iff.2 h2t]

end BitStrings

/-! ### Headline Chakaravarthy–Roy theorems -/

/-- **Chakaravarthy–Roy collapse (`SAT ∈ P/poly ⇒ Σ₂ ⊆ O₂P`)** [ChakaravarthyRoy2006]:
if `SAT` has polynomial-size circuits, then `Σ₂ ⊆ O₂P` for every instance encoding `enc`. -/
theorem SigmaP_two_subset_O2P_of_SAT (hSAT : SAT ∈ PPolyOn encCNF) (enc : α ↪ List Bool) :
    SigmaP 2 enc ⊆ O2P enc := by
  intro A hA
  obtain ⟨B, hB, hBA⟩ := exists_mem_SigmaP_encBits_preimage hA
  exact PolyTimeReducible.mem_O2P
    ⟨enc, ComputableInPolyTime.of_eq fun _ => rfl, fun a => (Set.ext_iff.mp hBA a).symm⟩
    (SigmaP_two_encBits_subset_O2P_of_SAT hSAT hB)

/-- **Chakaravarthy–Roy collapse (`SAT ∈ P/poly ⇒ PH = O₂P`)** [ChakaravarthyRoy2006]:
if `SAT` has polynomial-size circuits, then `PH = O₂P` for every instance encoding `enc`. -/
theorem PH_eq_O2P_of_SAT (hSAT : SAT ∈ PPolyOn encCNF) : PH enc = O2P enc := by
  rw [PH_eq_SigmaP_two_of_SAT hSAT]
  exact Set.Subset.antisymm (SigmaP_two_subset_O2P_of_SAT hSAT enc)
    (O2P_subset_S2P.trans S2P_subset_SigmaP_two)

/-- **Chakaravarthy–Roy exact biconditional (`NP ⊆ P/poly ↔ PH = O₂P`)** [ChakaravarthyRoy2006]:
`NP encBits ⊆ PPolyOn encBits` holds if and only if the polynomial hierarchy collapses to
oblivious symmetric alternation `O₂P`. -/
theorem NP_subset_PPolyOn_iff_PH_eq_O2P :
    NP encBits ⊆ PPolyOn encBits ↔ PH encBits = O2P encBits := by
  constructor
  · intro hNP
    exact PH_eq_O2P_of_SAT (NP_subset_PPolyOn_iff_SAT.1 hNP)
  · intro hPH
    have hNP_PH : NP encBits ⊆ PH encBits := by
      rw [← SigmaP_one]
      exact SigmaP_subset_PH 1
    exact (hPH ▸ hNP_PH).trans O2P_subset_PPolyOn

/-- **Chakaravarthy–Roy `SAT` biconditional (`SAT ∈ P/poly ↔ SAT ∈ O₂P`)** [ChakaravarthyRoy2006]:
`SAT` has polynomial-size circuits if and only if `SAT` lies in `O₂P`. -/
theorem SAT_mem_PPolyOn_iff_SAT_mem_O2P :
    SAT ∈ PPolyOn encCNF ↔ SAT ∈ O2P encCNF := by
  constructor
  · intro hSAT
    rw [← PH_eq_O2P_of_SAT hSAT]
    exact SigmaP_subset_PH 1 (SigmaP_one (enc := encCNF) ▸ SAT.mem_NP)
  · exact fun h => O2P_subset_PPolyOn h

/-! ### Chakaravarthy–Roy: `BPP ⊆ O₂P` -/

section BPPToO2P

open Finset

private theorem two_mul_bppO2PShifts_le_two_pow (m₀ n : ℕ) :
    2 * (12 * (m₀ + n + 12) * m₀ + n + 1) ≤ 2 ^ (m₀ + n + 12) := by
  have hpow (t : ℕ) : 24 * (t + 13) * (t + 13) ≤ 2 ^ (t + 12) := by
    induction t with
    | zero => decide
    | succ k ih =>
      calc 24 * (k + 1 + 13) * (k + 1 + 13)
          ≤ 2 * (24 * (k + 13) * (k + 13)) := by nlinarith
        _ ≤ 2 * 2 ^ (k + 12) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (k + 1 + 12) := by rw [← pow_succ', show k + 12 + 1 = k + 1 + 12 by omega]
  exact (by nlinarith : 2 * (12 * (m₀ + n + 12) * m₀ + n + 1) ≤
    24 * (m₀ + n + 13) * (m₀ + n + 13)).trans (hpow (m₀ + n))

/-- Lift a per-instance `ErrorExponentAt` bound on `S` across an injective encoding `enc` to a
uniform error bound over all `n`-bit strings `x : BitString n`. -/
private theorem card_filter_exists_enc_error_le {e p : Polynomial ℕ} {V : α × List Bool → Bool}
    {S : Set α} {b : Bool} (herr : ∀ a ∈ S, ErrorExponentAt enc e p V a b) (n : ℕ)
    (x : BitString n) [DecidablePred fun r : BitString (p.eval n) =>
      ∃ a : α, enc a = List.ofFn x ∧ a ∈ S ∧ V (a, List.ofFn r) = !b] :
    2 ^ e.eval n *
        #{r : BitString (p.eval n) |
          ∃ a : α, enc a = List.ofFn x ∧ a ∈ S ∧ V (a, List.ofFn r) = !b} ≤
      2 ^ p.eval n := by
  by_cases hex : ∃ a : α, enc a = List.ofFn x ∧ a ∈ S
  · obtain ⟨a, ha, haS⟩ := hex
    cases show (enc a).length = n by rw [ha, List.length_ofFn]
    have hfilt : (univ.filter fun r : BitString (p.eval (enc a).length) =>
        ∃ c : α, enc c = List.ofFn x ∧ c ∈ S ∧ V (c, List.ofFn r) = !b) =
        univ.filter fun r : BitString (p.eval (enc a).length) => V (a, List.ofFn r) = !b :=
      Finset.ext fun r => by
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun ⟨c, hc, _, hVc⟩ =>
          (congrArg (fun d => V (d, List.ofFn r))
            (enc.injective (hc.trans ha.symm))).symm.trans hVc,
          fun hVa => ⟨a, ha, haS, hVa⟩⟩
    exact hfilt ▸ herr a haS
  · rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun _ _ ⟨a, ha, haS, _⟩ => hex ⟨a, ha, haS⟩)]
    simp

/-- Input-oblivious shift-cover verifier for `BPP ⊆ O₂P`: checks whether each of `k` challenge
blocks from the NO witness is covered by at least one of `s` shift blocks from the YES witness. -/
private def bppO2PVerifier (enc : α ↪ List Bool) (pAmp sPoly kPoly : Polynomial ℕ)
    (V : α × List Bool → Bool) (x : α × List Bool) : Bool :=
  let n := (enc x.1).length
  let m := pAmp.eval n
  let s := sPoly.eval n
  let k := kPoly.eval n
  (List.range k).all fun j =>
    (List.range s).any fun i =>
      V (x.1, List.zipWith Bool.xor (BitString.listRow m j (x.2.drop (s * m)))
        (BitString.listRow m i (x.2.take (s * m))))

private theorem bppO2PVerifier_append_eq_true {pAmp sPoly kPoly : Polynomial ℕ}
    {V : α × List Bool → Bool} {a : α} {n : ℕ} {y z : List Bool}
    (ha : (enc a).length = n) (hy : y.length = sPoly.eval n * pAmp.eval n) :
    bppO2PVerifier enc pAmp sPoly kPoly V (a, y ++ z) = true ↔
      ∀ j : Fin (kPoly.eval n), ∃ i : Fin (sPoly.eval n),
        V (a, List.ofFn (BitString.block (BitString.ofList (kPoly.eval n * pAmp.eval n) z) j +
          BitString.block (BitString.ofList (sPoly.eval n * pAmp.eval n) y) i)) = true := by
  simp only [bppO2PVerifier, ha, List.all_eq_true, List.mem_range, List.any_eq_true,
    List.drop_left' hy, List.take_left' hy]
  refine ⟨fun h j => ?_, fun h j hj => ?_⟩
  · obtain ⟨i, hi, hVi⟩ := h j.val j.isLt
    exact ⟨⟨i, hi⟩, by rwa [BitString.listRow_eq_ofFn _ j z,
      BitString.listRow_eq_ofFn _ ⟨i, hi⟩ y, ← BitString.ofFn_add] at hVi⟩
  · obtain ⟨i, hVi⟩ := h ⟨j, hj⟩
    exact ⟨i.val, i.isLt, by rwa [BitString.listRow_eq_ofFn _ ⟨j, hj⟩ z,
      BitString.listRow_eq_ofFn _ i y, ← BitString.ofFn_add]⟩

end BPPToO2P

/-- **Chakaravarthy–Roy (`BPP ⊆ O₂P`)** ([GajulapalliLiVolkovich2024], Section 1.1.2, p. 23:3,
footnote 4, and Section 2.1, Definition 10, p. 23:9; historically introduced in
[ChakaravarthyRoy2006]): amplifying a `BPP` verifier and taking a union bound over all `≤ 2 ^ n`
inputs of encoded length `n` yields input-oblivious Lautemann shift covers for YES instances and
input-oblivious refuting challenge tuples for NO instances. -/
theorem BPP_subset_O2P : BPP enc ⊆ O2P enc := by
  rintro A ⟨p₀, V₀, hV₀, hdec⟩
  set e : Polynomial ℕ := p₀ + Polynomial.X + Polynomial.C 12
  set pAmp : Polynomial ℕ := 12 * e * p₀
  let V : α × List Bool → Bool := Complexity.repeatMajority enc (6 * e) p₀ V₀
  have hV := computableInPolyTime_repeatMajority hV₀ (6 * e) p₀
  have hAmp : DecidesWithErrorExponent enc e pAmp V A := hdec.repeatMajority e
  set sPoly : Polynomial ℕ := pAmp + Polynomial.X + 1
  set kPoly : Polynomial ℕ := sPoly * pAmp + Polynomial.X + 1
  refine ⟨sPoly * pAmp, kPoly * pAmp, bppO2PVerifier enc pAmp sPoly kPoly V,
    by polytime [bppO2PVerifier], fun n => ?_⟩
  classical
  set m₀ := p₀.eval n
  set E := e.eval n
  set m := pAmp.eval n
  set s := sPoly.eval n
  set k := kPoly.eval n
  have hparams : E = m₀ + n + 12 ∧ m = 12 * E * m₀ ∧ s = m + n + 1 ∧ k = s * m + n + 1 := by
    simp [E, e, m, pAmp, s, sPoly, k, kPoly, m₀]
  obtain ⟨u, hu⟩ := BitString.exists_forall_forall_exists_add_mem (e := E) (s := s)
    (fun x : BitString n => Finset.univ.filter fun r : BitString m =>
      ¬ (∃ a : α, enc a = List.ofFn x ∧ a ∈ A ∧ V (a, List.ofFn r) = false))
    (fun x => by
      simpa [Finset.compl_filter] using
        card_filter_exists_enc_error_le (S := A) (b := true) (fun a => (hAmp a).1) n x)
    (by
      rw [BitString.card, ← pow_add]
      exact Nat.pow_lt_pow_right one_lt_two
        (lt_of_lt_of_le (by omega : n + m < 1 * s) (Nat.mul_le_mul_right s (by omega))))
  obtain ⟨zVec, hzVec⟩ := BitString.exists_forall_exists_forall_add_notMem (e := E) (s := s)
    (k := k) (fun x : BitString n => Finset.univ.filter fun r : BitString m =>
      ∃ a : α, enc a = List.ofFn x ∧ a ∈ Aᶜ ∧ V (a, List.ofFn r) = true)
    (fun x => card_filter_exists_enc_error_le (S := Aᶜ) (b := false) (fun a => (hAmp a).2) n x)
    (by
      rw [hparams.2.2.1, hparams.2.1, hparams.1]
      exact two_mul_bppO2PShifts_le_two_pow m₀ n)
    (by
      rw [BitString.card, ← pow_add]
      exact Nat.pow_lt_pow_right one_lt_two (by omega))
  let y : List Bool := List.ofFn (BitString.blocksEquiv.symm u)
  let z : List Bool := List.ofFn (BitString.blocksEquiv.symm zVec)
  have hy_len : y.length = s * m := by simp [y]
  refine ⟨y, z, by simpa [s, m] using hy_len, by simp [z, k, m], fun a ha => ?_⟩
  have ha_ofFn : enc a = List.ofFn (BitString.ofList n (enc a)) := (BitString.ofFn_ofList ha).symm
  refine ⟨fun hmem z' _ => (bppO2PVerifier_append_eq_true ha hy_len).2 fun j => ?_,
    fun hnot y' hy' => Bool.eq_false_iff.2 fun htrue => ?_⟩
  · obtain ⟨i, hi⟩ := hu (BitString.ofList n (enc a))
      (BitString.block (BitString.ofList (k * m) z') j)
    exact ⟨i, by simpa only [y, BitString.ofList_ofFn, BitString.block_blocksEquiv_symm] using
      Bool.eq_true_of_not_eq_false fun hf => (Finset.mem_filter.1 hi).2 ⟨a, ha_ofFn, hmem, hf⟩⟩
  · obtain ⟨j, hj⟩ := hzVec (BitString.ofList n (enc a))
      (BitString.block (BitString.ofList (s * m) y'))
    obtain ⟨i, hVi⟩ := (bppO2PVerifier_append_eq_true ha (by simpa [s, m] using hy')).1 htrue j
    exact hj i (Finset.mem_filter.2 ⟨Finset.mem_univ _, a, ha_ofFn, hnot, by
      simpa only [z, BitString.ofList_ofFn, BitString.block_blocksEquiv_symm] using hVi⟩)

end Cslib.Complexity
