/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.ChannelSynchronization
public import CslibFrontier.Computability.Languages.Code.SolidFourBlocks
import CslibFrontier.Foundations.Data.List.Append

/-!
# Decoding four-block codes over the deletion channel `δ(1, l)`

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, §12, Theorem 12.1, p. 598] state that
the four-block code `K = {0^{f(r)} 1^{r₂} 0^{r₁} 1^{g(r)} | r = (r₁, r₂) ∈ 𝕄}` is a solid code,
and that every finite subset `K'` of `K` is right `δ(1, l)`-decodable, where `l` is the maximal
length of a word in `K'`. Here `𝕄 = (ℕ \ {1}) × (ℕ \ {1})` with `ℕ` the positive integers,
`f(r₁, r₂) = x r₁ + y r₂` with `x, y ∈ ℕ \ {1}`, `x ≠ y`, and `g : 𝕄 → ℕ \ {1}` (p. 597).
The solid-code half is in the module SolidFourBlocks. This file proves the decodability half for
finite messages (`η = *`): right `(γ, *)`-decodability (Definition 4.4, p. 538) presupposes that
the code is `(γ, *)`-correcting, and both are proved. The source attributes the theorem to its
reference [57], which was not consulted; the proof here is original.

The decodability half does not need the solidity hypothesis on `g` (whose printed form has the
roles of `r₁` and `r₂` swapped, see SolidFourBlocks). The proof uses only:

* `f, g ≥ 2` on `𝕄`, so that one deletion never removes a whole block;
* `f(r + eᵢ) ∉ {f(r) - 1, f(r)}` for the unit vectors `e₁`, `e₂` (for instance, `f` strictly
  increasing in each argument) and `f(r + e₁) ≠ f(r + e₂)` on `𝕄`, so that the four block
  lengths of a word with at most one deletion determine the codeword.

The linear `f = x r₁ + y r₂` satisfies these for all positive `x ≠ y`. Finiteness of `K'` is only
used in the source to define `l`; the proof works for every `l` that bounds the lengths of the
words of `K'`. Since `δ(1, l)` deletes at most one letter in any `l` consecutive positions, each
codeword of a message loses at most one letter, so a received message splits uniquely into the
four-block images of its codewords.

The theorem does not name a decoding delay. In Definition 4.4 the delay ranges over the
chapter's `ℕ`, the positive integers (p. 516), and every positive delay works. Delay `0`, which
`Channel.IsRightDecodable` also admits, fails for every code with a nonempty word
(`not_isRightDecodable_deletion_zero`: a missing last letter of the received word cannot be told
apart from a deletion).

## Main results

* `Channel.isCorrecting_and_isRightDecodable_deletion_of_subset_fourBlockCode`: subsets of `K`
  with word lengths at most `l` are `(δ(1, l), *)`-correcting and right
  `(δ(1, l), *)`-decodable with every positive delay.
* `Channel.isCorrecting_and_isRightDecodable_deletion_linear`: Theorem 12.1 (decodability part,
  `η = *`) for `f = x r₁ + y r₂` with `x, y > 0`, `x ≠ y`.
* `Channel.isCorrecting_and_isRightDecodable_deletion_example`: the same for Example 12.1.
* `Channel.not_isRightDecodable_deletion_zero`: no code with a nonempty word is right
  `(δ(1, l), *)`-decodable with delay `0`.

## Not covered

Right-infinite messages (`η = ≤ω`), the left decodability notions, and the decoding algorithm.

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

public section

namespace Cslib.Language

open List

variable {α : Type*}

/-! ### Deletion sets -/

/-- Deleting from a word placed at position `j + k` is deleting with the set shifted by `k`. -/
private theorem eraseFrom_add (D : Set ℕ) (k : ℕ) :
    ∀ (j : ℕ) (w : List α), eraseFrom D (j + k) w = eraseFrom {i | i + k ∈ D} j w
  | _, [] => rfl
  | j, c :: w => by
    by_cases h : j + k ∈ D
    · rw [eraseFrom_cons_of_mem c w h, eraseFrom_cons_of_mem (D := {i | i + k ∈ D}) c w h,
        Nat.add_right_comm, eraseFrom_add D k (j + 1) w]
    · rw [eraseFrom_cons_of_notMem c w h, eraseFrom_cons_of_notMem (D := {i | i + k ∈ D}) c w h,
        Nat.add_right_comm, eraseFrom_add D k (j + 1) w]

private theorem IsWindowed.preimage_add {l : ℕ} {D : Set ℕ} (h : IsWindowed 1 l D) (k : ℕ) :
    IsWindowed 1 l {i | i + k ∈ D} :=
  isWindowed_one_iff.mpr fun i hi j hj hij => by
    have := isWindowed_one_iff.mp h _ hi _ hj (by omega)
    omega

private theorem isWindowed_singleton (l n : ℕ) : IsWindowed 1 l {n} :=
  isWindowed_one_iff.mpr fun i hi j hj hij => by
    simp only [Set.mem_singleton_iff] at hi hj
    omega

/-- Under `δ(1, l)`, a word of length at most `l` loses at most one letter. -/
private theorem length_le_length_eraseFrom_add_one {l : ℕ} {D : Set ℕ} (hD : IsWindowed 1 l D)
    (k : ℕ) {w : List α} (hw : w.length ≤ l) : w.length ≤ (eraseFrom D k w).length + 1 := by
  have h₁ := length_eraseFrom_add_ncard D k w
  have h₂ : (D ∩ Set.Ico k (k + w.length)).ncard ≤ (D ∩ Set.Ico k (k + l)).ncard :=
    Set.ncard_le_ncard (Set.inter_subset_inter_right _ (Set.Ico_subset_Ico_right (by omega)))
      ((Set.finite_Ico _ _).subset Set.inter_subset_right)
  have h₃ := hD k
  omega

/-! ### Four-run words -/

/-- The word `a^{p+1} b^{q+1} a^{s+1} b^{t+1}`. -/
private def fourRuns (a b : α) (p q s t : ℕ) : List α :=
  replicate (p + 1) a ++ (replicate (q + 1) b ++ (replicate (s + 1) a ++ replicate (t + 1) b))

/-- `fourRuns a b p q s t` is the codeword with index `(r₁, r₂)` with at most one letter
deleted. -/
private def IsImage (f g : ℕ → ℕ → ℕ) (r₁ r₂ p q s t : ℕ) : Prop :=
  p + 1 ≤ f r₁ r₂ ∧ q + 1 ≤ r₂ ∧ s + 1 ≤ r₁ ∧ t + 1 ≤ g r₁ r₂ ∧
    f r₁ r₂ + r₂ + r₁ + g r₁ r₂ ≤ p + q + s + t + 5

private theorem replicate_append_cons_inj {c d : α} (hcd : c ≠ d) {m n : ℕ} {x y : List α}
    (h : replicate m c ++ d :: x = replicate n c ++ d :: y) : m = n ∧ x = y := by
  have hm : ∀ k, d ∉ replicate k c := fun k hk => hcd (eq_of_mem_replicate hk).symm
  obtain ⟨h₁, h₂⟩ := (List.append_cons_inj_of_notMem_prefix (hm m) (hm n)).mp h
  exact ⟨replicate_left_inj.mp h₁, h₂⟩

/-- A four-run word followed by a word that is empty or starts with `a` determines the four runs
and the rest. -/
private theorem fourRuns_append_inj {a b : α} (hab : a ≠ b) {p q s t p' q' s' t' : ℕ}
    {X X' Y Y' : List α} (hX : X ++ [a] = a :: Y) (hX' : X' ++ [a] = a :: Y')
    (h : fourRuns a b p q s t ++ X = fourRuns a b p' q' s' t' ++ X') :
    p = p' ∧ q = q' ∧ s = s' ∧ t = t' ∧ X = X' := by
  have h' := congrArg (· ++ [a]) h
  simp only [fourRuns, append_assoc, hX, hX', replicate_succ, cons_append, cons.injEq,
    true_and] at h'
  obtain ⟨rfl, h₁⟩ := replicate_append_cons_inj hab h'
  obtain ⟨rfl, h₂⟩ := replicate_append_cons_inj hab.symm h₁
  obtain ⟨rfl, h₃⟩ := replicate_append_cons_inj hab h₂
  obtain ⟨rfl, -⟩ := replicate_append_cons_inj hab.symm h₃
  exact ⟨rfl, rfl, rfl, rfl, List.append_cancel_left h⟩

/-- A word obtained from a four-block word by at most one deletion is a four-run word. -/
private theorem eraseFrom_fourBlockWord {a b : α} {f g : ℕ → ℕ → ℕ} {l r₁ r₂ : ℕ} {D : Set ℕ}
    (hf : 2 ≤ f r₁ r₂) (hg : 2 ≤ g r₁ r₂) (h₁ : 2 ≤ r₁) (h₂ : 2 ≤ r₂) (hD : IsWindowed 1 l D)
    (hl : (fourBlockWord a b f g r₁ r₂).length ≤ l) (k : ℕ) :
    ∃ p q s t, eraseFrom D k (fourBlockWord a b f g r₁ r₂) = fourRuns a b p q s t ∧
      IsImage f g r₁ r₂ p q s t := by
  have hlen := length_le_length_eraseFrom_add_one hD k hl
  have hsub := eraseFrom_sublist D k (fourBlockWord a b f g r₁ r₂)
  generalize eraseFrom D k (fourBlockWord a b f g r₁ r₂) = x at hlen hsub
  obtain ⟨x₁, y₁, rfl, hx₁, hy₁⟩ := sublist_append_iff.mp hsub
  obtain ⟨x₂, y₂, rfl, hx₂, hy₂⟩ := sublist_append_iff.mp hy₁
  obtain ⟨x₃, x₄, rfl, hx₃, hx₄⟩ := sublist_append_iff.mp hy₂
  obtain ⟨n₁, hn₁, rfl⟩ := sublist_replicate_iff.mp hx₁
  obtain ⟨n₂, hn₂, rfl⟩ := sublist_replicate_iff.mp hx₂
  obtain ⟨n₃, hn₃, rfl⟩ := sublist_replicate_iff.mp hx₃
  obtain ⟨n₄, hn₄, rfl⟩ := sublist_replicate_iff.mp hx₄
  simp only [fourBlockWord, length_append, length_replicate] at hlen
  refine ⟨n₁ - 1, n₂ - 1, n₃ - 1, n₄ - 1, ?_, by unfold IsImage; omega⟩
  simp only [fourRuns, show n₁ - 1 + 1 = n₁ by omega, show n₂ - 1 + 1 = n₂ by omega,
    show n₃ - 1 + 1 = n₃ by omega, show n₄ - 1 + 1 = n₄ by omega]

/-! ### Messages over a four-block code -/

section Messages

variable {a b : α} {f g : ℕ → ℕ → ℕ} {K : Set (List α)} {l : ℕ}

/-- Two codewords with a common image under at most one deletion coincide. -/
private theorem eq_of_isImage
    (hf₁ : ∀ r₁ r₂, 2 ≤ r₁ → 2 ≤ r₂ → f r₁ r₂ < f (r₁ + 1) r₂ ∨ f (r₁ + 1) r₂ + 1 < f r₁ r₂)
    (hf₂ : ∀ r₁ r₂, 2 ≤ r₁ → 2 ≤ r₂ → f r₁ r₂ < f r₁ (r₂ + 1) ∨ f r₁ (r₂ + 1) + 1 < f r₁ r₂)
    (hf₁₂ : ∀ r₁ r₂, 2 ≤ r₁ → 2 ≤ r₂ → f (r₁ + 1) r₂ ≠ f r₁ (r₂ + 1))
    {r₁ r₂ r₁' r₂' p q s t : ℕ} (h₁ : 2 ≤ r₁) (h₂ : 2 ≤ r₂) (h₁' : 2 ≤ r₁') (h₂' : 2 ≤ r₂')
    (h : IsImage f g r₁ r₂ p q s t) (h' : IsImage f g r₁' r₂' p q s t) :
    r₁ = r₁' ∧ r₂ = r₂' := by
  obtain ⟨hp, hq, hs, ht, hsum⟩ := h
  obtain ⟨hp', hq', hs', ht', hsum'⟩ := h'
  have A := hf₁ r₁ r₂ h₁ h₂
  have A' := hf₁ r₁' r₂ h₁' h₂
  have B := hf₂ r₁ r₂ h₁ h₂
  have B' := hf₂ r₁ r₂' h₁ h₂'
  have C := hf₁₂ r₁ r₂' h₁ h₂'
  have C' := hf₁₂ r₁' r₂ h₁' h₂
  have e₁ : r₁ = r₁' + 1 ∨ r₁ = r₁' ∨ r₁' = r₁ + 1 := by omega
  have e₂ : r₂ = r₂' + 1 ∨ r₂ = r₂' ∨ r₂' = r₂ + 1 := by omega
  rcases e₁ with rfl | rfl | rfl <;> rcases e₂ with rfl | rfl | rfl <;> omega

variable (hab : a ≠ b) (hf : ∀ r₁ r₂, 2 ≤ r₁ → 2 ≤ r₂ → 2 ≤ f r₁ r₂)
  (hg : ∀ r₁ r₂, 2 ≤ r₁ → 2 ≤ r₂ → 2 ≤ g r₁ r₂) (hK : K ⊆ fourBlockCode a b f g)
  (hl : ∀ w ∈ K, w.length ≤ l)

include hf hg hK hl in
/-- The image of a nonempty message: the image of its first codeword is a four-run word. -/
private theorem eraseFrom_cons_flatten {D : Set ℕ} (hD : IsWindowed 1 l D) {c : List α}
    (hc : c ∈ K) (L : List (List α)) (k : ℕ) :
    ∃ r₁ r₂ p q s t, 2 ≤ r₁ ∧ 2 ≤ r₂ ∧ c = fourBlockWord a b f g r₁ r₂ ∧
      IsImage f g r₁ r₂ p q s t ∧
        eraseFrom D k (c :: L).flatten =
          fourRuns a b p q s t ++ eraseFrom D (k + c.length) L.flatten := by
  obtain ⟨r₁, r₂, h₁, h₂, rfl⟩ := hK hc
  obtain ⟨p, q, s, t, he, hI⟩ :=
    eraseFrom_fourBlockWord (hf r₁ r₂ h₁ h₂) (hg r₁ r₂ h₁ h₂) h₁ h₂ hD (hl _ hc) k
  exact ⟨r₁, r₂, p, q, s, t, h₁, h₂, rfl, hI, by rw [flatten_cons, eraseFrom_append, he]⟩

include hf hg hK hl in
/-- The image of a message is empty or starts with `a`. -/
private theorem exists_eraseFrom_flatten_append {D : Set ℕ} (hD : IsWindowed 1 l D) (k : ℕ) :
    ∀ L : List (List α), (∀ c ∈ L, c ∈ K) → ∃ Y, eraseFrom D k L.flatten ++ [a] = a :: Y
  | [], _ => ⟨[], rfl⟩
  | c :: L, hL => by
    obtain ⟨-, -, p, q, s, t, -, -, -, -, he⟩ :=
      eraseFrom_cons_flatten hf hg hK hl hD (hL c mem_cons_self) L k
    exact ⟨_, by rw [he]; rfl⟩

include hab hf hg hK hl in
/-- Two messages with a common image under `δ(1, l)` coincide. -/
private theorem eq_of_eraseFrom_flatten_eq
    (hf₁ : ∀ r₁ r₂, 2 ≤ r₁ → 2 ≤ r₂ → f r₁ r₂ < f (r₁ + 1) r₂ ∨ f (r₁ + 1) r₂ + 1 < f r₁ r₂)
    (hf₂ : ∀ r₁ r₂, 2 ≤ r₁ → 2 ≤ r₂ → f r₁ r₂ < f r₁ (r₂ + 1) ∨ f r₁ (r₂ + 1) + 1 < f r₁ r₂)
    (hf₁₂ : ∀ r₁ r₂, 2 ≤ r₁ → 2 ≤ r₂ → f (r₁ + 1) r₂ ≠ f r₁ (r₂ + 1)) :
    ∀ (L₁ L₂ : List (List α)), (∀ c ∈ L₁, c ∈ K) → (∀ c ∈ L₂, c ∈ K) →
      ∀ {D₁ D₂ : Set ℕ} {k₁ k₂ : ℕ}, IsWindowed 1 l D₁ → IsWindowed 1 l D₂ →
        eraseFrom D₁ k₁ L₁.flatten = eraseFrom D₂ k₂ L₂.flatten → L₁ = L₂
  | [], [], _, _, _, _, _, _, _, _, _ => rfl
  | [], c :: L, _, hL, _, _, _, k₂, _, hD₂, h => by
    obtain ⟨-, -, p, q, s, t, -, -, -, -, he⟩ :=
      eraseFrom_cons_flatten hf hg hK hl hD₂ (hL c mem_cons_self) L k₂
    rw [he] at h
    simp [fourRuns] at h
  | c :: L, [], hL, _, _, _, k₁, _, hD₁, _, h => by
    obtain ⟨-, -, p, q, s, t, -, -, -, -, he⟩ :=
      eraseFrom_cons_flatten hf hg hK hl hD₁ (hL c mem_cons_self) L k₁
    rw [he] at h
    simp [fourRuns] at h
  | c₁ :: L₁, c₂ :: L₂, hL₁, hL₂, _, _, k₁, k₂, hD₁, hD₂, h => by
    have hL₁' : ∀ c ∈ L₁, c ∈ K := fun c hc => hL₁ c (mem_cons_of_mem _ hc)
    have hL₂' : ∀ c ∈ L₂, c ∈ K := fun c hc => hL₂ c (mem_cons_of_mem _ hc)
    obtain ⟨r₁, r₂, p, q, s, t, h₁, h₂, rfl, hI, he⟩ :=
      eraseFrom_cons_flatten hf hg hK hl hD₁ (hL₁ _ mem_cons_self) L₁ k₁
    obtain ⟨r₁', r₂', p', q', s', t', h₁', h₂', rfl, hI', he'⟩ :=
      eraseFrom_cons_flatten hf hg hK hl hD₂ (hL₂ _ mem_cons_self) L₂ k₂
    obtain ⟨Y, hY⟩ := exists_eraseFrom_flatten_append hf hg hK hl hD₁ _ L₁ hL₁'
    obtain ⟨Y', hY'⟩ := exists_eraseFrom_flatten_append hf hg hK hl hD₂ _ L₂ hL₂'
    rw [he, he'] at h
    obtain ⟨rfl, rfl, rfl, rfl, hrest⟩ := fourRuns_append_inj hab hY hY' h
    obtain ⟨rfl, rfl⟩ := eq_of_isImage hf₁ hf₂ hf₁₂ h₁ h₂ h₁' h₂' hI hI'
    rw [eq_of_eraseFrom_flatten_eq hf₁ hf₂ hf₁₂ L₁ L₂ hL₁' hL₂' hD₁ hD₂ hrest]

end Messages

namespace Channel

variable {a b : α} {f g : ℕ → ℕ → ℕ} {K : Set (List α)} {l : ℕ}

private theorem isCorrecting_deletion_of_subset_fourBlockCode (hab : a ≠ b)
    (hf : ∀ r₁ r₂, 2 ≤ r₁ → 2 ≤ r₂ → 2 ≤ f r₁ r₂)
    (hf₁ : ∀ r₁ r₂, 2 ≤ r₁ → 2 ≤ r₂ → f r₁ r₂ < f (r₁ + 1) r₂ ∨ f (r₁ + 1) r₂ + 1 < f r₁ r₂)
    (hf₂ : ∀ r₁ r₂, 2 ≤ r₁ → 2 ≤ r₂ → f r₁ r₂ < f r₁ (r₂ + 1) ∨ f r₁ (r₂ + 1) + 1 < f r₁ r₂)
    (hf₁₂ : ∀ r₁ r₂, 2 ≤ r₁ → 2 ≤ r₂ → f (r₁ + 1) r₂ ≠ f r₁ (r₂ + 1))
    (hg : ∀ r₁ r₂, 2 ≤ r₁ → 2 ≤ r₂ → 2 ≤ g r₁ r₂) (hK : K ⊆ fourBlockCode a b f g)
    (hl : ∀ w ∈ K, w.length ≤ l) : (deletion 1 l : Channel α).IsCorrecting K := by
  have hE : IsWindowed 1 l (∅ : Set ℕ) := fun _ => by simp
  refine ⟨fun L₁ L₂ h₁ h₂ h => eq_of_eraseFrom_flatten_eq hab hf hg hK hl hf₁ hf₂ hf₁₂ L₁ L₂ h₁ h₂
    (k₁ := 0) (k₂ := 0) hE hE (by rw [eraseFrom_empty, eraseFrom_empty, h]), ?_⟩
  rintro _ ⟨L₁, h₁, rfl⟩ _ ⟨L₂, h₂, rfl⟩ hne
  refine Set.disjoint_left.mpr fun o ho₁ ho₂ => hne ?_
  obtain ⟨D₁, hD₁, he₁⟩ := mem_outputs_deletion.mp ho₁
  obtain ⟨D₂, hD₂, he₂⟩ := mem_outputs_deletion.mp ho₂
  cases o with
  | inf _ => simp only [IsDeletion] at he₁
  | fin z =>
    simp only [IsDeletion] at he₁ he₂
    rw [eq_of_eraseFrom_flatten_eq hab hf hg hK hl hf₁ hf₂ hf₁₂ L₁ L₂ h₁ h₂ hD₁ hD₂
      (he₁.symm.trans he₂)]

private theorem isRightDecodable_deletion_of_subset_fourBlockCode [Inhabited α] (hab : a ≠ b)
    (hf : ∀ r₁ r₂, 2 ≤ r₁ → 2 ≤ r₂ → 2 ≤ f r₁ r₂)
    (hf₁ : ∀ r₁ r₂, 2 ≤ r₁ → 2 ≤ r₂ → f r₁ r₂ < f (r₁ + 1) r₂ ∨ f (r₁ + 1) r₂ + 1 < f r₁ r₂)
    (hf₂ : ∀ r₁ r₂, 2 ≤ r₁ → 2 ≤ r₂ → f r₁ r₂ < f r₁ (r₂ + 1) ∨ f r₁ (r₂ + 1) + 1 < f r₁ r₂)
    (hf₁₂ : ∀ r₁ r₂, 2 ≤ r₁ → 2 ≤ r₂ → f (r₁ + 1) r₂ ≠ f r₁ (r₂ + 1))
    (hg : ∀ r₁ r₂, 2 ≤ r₁ → 2 ≤ r₂ → 2 ≤ g r₁ r₂) (hK : K ⊆ fourBlockCode a b f g)
    (hl : ∀ w ∈ K, w.length ≤ l) {d : ℕ} (hd : 0 < d) :
    (deletion 1 l : Channel α).IsRightDecodable K d := by
  rintro _ ⟨W, hWK, hW⟩ w' x y u hu u' hu' v hv hvK hxw ⟨t₀, rfl⟩ hA
  obtain rfl := WordSchema.fin.inj hW
  obtain ⟨c, v, rfl⟩ := List.exists_cons_of_length_pos (show 0 < v.length by omega)
  have hx := hA.mem_outputs_segment (s := 0) (p := 1) Nat.one_pos (by simp)
  have hy := hA.mem_outputs_segment (s := 1) (p := 1) Nat.one_pos (by simp)
  simp only [drop_zero, take_succ_cons, take_zero, flatten_cons, flatten_nil, append_nil,
    drop_succ_cons] at hx hy
  obtain ⟨Dx, hDx, hx⟩ := mem_outputs_deletion.mp hx
  obtain ⟨Dy, hDy, hy⟩ := mem_outputs_deletion.mp hy
  obtain ⟨D, hD, hxw⟩ := mem_outputs_deletion.mp hxw
  simp only [IsDeletion] at hx hy hxw
  obtain ⟨r₁, r₂, p, q, s, t, h₁, h₂, rfl, hI, hex⟩ :=
    eraseFrom_cons_flatten hf hg hK hl hDx hu [] 0
  obtain ⟨_, _, _, _, _, _, -, -, -, -, hey⟩ :=
    eraseFrom_cons_flatten hf hg hK hl hDy (hvK c mem_cons_self) v 0
  obtain ⟨r₁', r₂', p', q', s', t', h₁', h₂', rfl, hI', hexw⟩ :=
    eraseFrom_cons_flatten hf hg hK hl hD hu' W 0
  simp only [flatten_cons, flatten_nil, append_nil, eraseFrom_nil] at hex hey hexw
  obtain ⟨Y, hY⟩ := exists_eraseFrom_flatten_append hf hg hK hl hD _ W hWK
  have hw' : ∃ Y, y ++ t₀ ++ [a] = a :: Y := ⟨_, by rw [hy, hey]; rfl⟩
  obtain ⟨Y', hY'⟩ := hw'
  rw [hx, hex, hexw] at hxw
  obtain ⟨rfl, rfl, rfl, rfl, hw⟩ := fourRuns_append_inj hab hY' hY hxw
  obtain ⟨rfl, rfl⟩ := eq_of_isImage hf₁ hf₂ hf₁₂ h₁ h₂ h₁' h₂' hI hI'
  refine ⟨rfl, mem_outputs_deletion.mpr
    ⟨_, hD.preimage_add (fourBlockWord a b f g r₁ r₂).length, ?_⟩⟩
  simp only [IsDeletion]
  rw [hw, ← eraseFrom_add]

/-- **[JurgensenKonstantinidis1997, Theorem 12.1, p. 598]**, decodability part, `η = *`: a set
`K` of four-block words `a^{f(r)} b^{r₂} a^{r₁} b^{g(r)}` (`r₁, r₂ ≥ 2`) of length at most `l` is
`(δ(1, l), *)`-correcting (Definition 4.1(b), p. 531), as Definition 4.4 presupposes, and right
`(δ(1, l), *)`-decodable (Definition 4.4, p. 538) with every positive delay. The hypotheses are
sufficient conditions: `f, g ≥ 2` keeps every block nonempty after one deletion, and the
conditions on `f` (`f(r + eᵢ)` is not `f(r) - 1` or `f(r)`, and `f(r + e₁) ≠ f(r + e₂)`) make the
block lengths of a codeword with at most one deletion determine the codeword. The solidity
hypothesis of the source is not used. The source cites its reference [57]; the proof is
original. -/
theorem isCorrecting_and_isRightDecodable_deletion_of_subset_fourBlockCode [Inhabited α]
    (hab : a ≠ b) (hf : ∀ r₁ r₂, 2 ≤ r₁ → 2 ≤ r₂ → 2 ≤ f r₁ r₂)
    (hf₁ : ∀ r₁ r₂, 2 ≤ r₁ → 2 ≤ r₂ → f r₁ r₂ < f (r₁ + 1) r₂ ∨ f (r₁ + 1) r₂ + 1 < f r₁ r₂)
    (hf₂ : ∀ r₁ r₂, 2 ≤ r₁ → 2 ≤ r₂ → f r₁ r₂ < f r₁ (r₂ + 1) ∨ f r₁ (r₂ + 1) + 1 < f r₁ r₂)
    (hf₁₂ : ∀ r₁ r₂, 2 ≤ r₁ → 2 ≤ r₂ → f (r₁ + 1) r₂ ≠ f r₁ (r₂ + 1))
    (hg : ∀ r₁ r₂, 2 ≤ r₁ → 2 ≤ r₂ → 2 ≤ g r₁ r₂) (hK : K ⊆ fourBlockCode a b f g)
    (hl : ∀ w ∈ K, w.length ≤ l) :
    (deletion 1 l : Channel α).IsCorrecting K ∧
      ∀ d, 0 < d → (deletion 1 l : Channel α).IsRightDecodable K d :=
  ⟨isCorrecting_deletion_of_subset_fourBlockCode hab hf hf₁ hf₂ hf₁₂ hg hK hl,
    fun _ hd => isRightDecodable_deletion_of_subset_fourBlockCode hab hf hf₁ hf₂ hf₁₂ hg hK hl hd⟩

/-- **[JurgensenKonstantinidis1997, Theorem 12.1, p. 598]**, decodability part, `η = *`, for
the linear `f(r₁, r₂) = x r₁ + y r₂` of the source: if `l` bounds the lengths of the words of
`K ⊆ {a^{f(r)} b^{r₂} a^{r₁} b^{g(r)} | r ∈ 𝕄}`, then `K` is `(δ(1, l), *)`-correcting and right
`(δ(1, l), *)`-decodable with every positive delay. The source takes `x, y ≥ 2`, `x ≠ y`, `K`
finite and `l` the maximal length of its words; here `x, y ≥ 1`, `x ≠ y`, and `l` is any bound.
The solidity hypothesis of the source is not needed. The proof is original. -/
theorem isCorrecting_and_isRightDecodable_deletion_linear [Inhabited α] (hab : a ≠ b)
    {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y)
    (hg : ∀ r₁ r₂, 2 ≤ r₁ → 2 ≤ r₂ → 2 ≤ g r₁ r₂)
    (hK : K ⊆ fourBlockCode a b (fun r₁ r₂ => x * r₁ + y * r₂) g)
    (hl : ∀ w ∈ K, w.length ≤ l) :
    (deletion 1 l : Channel α).IsCorrecting K ∧
      ∀ d, 0 < d → (deletion 1 l : Channel α).IsRightDecodable K d := by
  have hf : ∀ r₁ r₂, 2 ≤ r₁ → 2 ≤ r₂ → 2 ≤ x * r₁ + y * r₂ := fun r₁ r₂ h₁ _ =>
    le_add_right (h₁.trans (Nat.le_mul_of_pos_left r₁ hx))
  have hf₁ : ∀ r₁ r₂, 2 ≤ r₁ → 2 ≤ r₂ → x * r₁ + y * r₂ < x * (r₁ + 1) + y * r₂ ∨
      x * (r₁ + 1) + y * r₂ + 1 < x * r₁ + y * r₂ := fun _ _ _ _ => by rw [Nat.mul_succ]; omega
  have hf₂ : ∀ r₁ r₂, 2 ≤ r₁ → 2 ≤ r₂ → x * r₁ + y * r₂ < x * r₁ + y * (r₂ + 1) ∨
      x * r₁ + y * (r₂ + 1) + 1 < x * r₁ + y * r₂ := fun _ _ _ _ => by rw [Nat.mul_succ]; omega
  have hf₁₂ : ∀ r₁ r₂, 2 ≤ r₁ → 2 ≤ r₂ → x * (r₁ + 1) + y * r₂ ≠ x * r₁ + y * (r₂ + 1) :=
    fun _ _ _ _ => by rw [Nat.mul_succ, Nat.mul_succ]; omega
  exact isCorrecting_and_isRightDecodable_deletion_of_subset_fourBlockCode hab hf hf₁ hf₂ hf₁₂ hg
    hK hl

/-- **[JurgensenKonstantinidis1997, Example 12.1, p. 598]**, decodability part, `η = *`: every
set `K` of words `a^{2r₁+3r₂} b^{r₂} a^{r₁} b^{⌊r₁/2⌋+1}` (`r₁, r₂ ≥ 2`) of length at most `l` is
`(δ(1, l), *)`-correcting and right `(δ(1, l), *)`-decodable with every positive delay. -/
theorem isCorrecting_and_isRightDecodable_deletion_example [Inhabited α] (hab : a ≠ b)
    (hK : K ⊆ fourBlockCode a b (fun r₁ r₂ => 2 * r₁ + 3 * r₂) (fun r₁ _ => r₁ / 2 + 1))
    (hl : ∀ w ∈ K, w.length ≤ l) :
    (deletion 1 l : Channel α).IsCorrecting K ∧
      ∀ d, 0 < d → (deletion 1 l : Channel α).IsRightDecodable K d :=
  isCorrecting_and_isRightDecodable_deletion_linear hab (by decide) (by decide) (by decide)
    (fun r₁ _ h₁ _ => by omega) hK hl

/-- Delay `0` is never possible over `δ(1, l)`: if `K` contains a nonempty word `z c`, the
received word `z c` for the message `z c` factors as `(z)(c)`, where `z` is an output on the
codeword `z c` with its last letter deleted, while `c` is not an output on the empty message.
So in [JurgensenKonstantinidis1997, Theorem 12.1, p. 598] the decoding delay is at least `1`. -/
theorem not_isRightDecodable_deletion_zero [Inhabited α] {w : List α} (hw : w ∈ K)
    (hne : w ≠ []) : ¬ (deletion 1 l : Channel α).IsRightDecodable K 0 := by
  obtain ⟨z, c, rfl⟩ : ∃ z c, w = z ++ [c] :=
    ⟨w.dropLast, w.getLast hne, (dropLast_append_getLast hne).symm⟩
  intro h
  have hz : WordSchema.fin z ∈ (deletion 1 l : Channel α).outputs (.fin (z ++ [c])) := by
    refine mem_outputs_deletion.mpr ⟨{z.length}, isWindowed_singleton l _, ?_⟩
    simp only [IsDeletion]
    rw [← Nat.zero_add z.length, eraseFrom_singleton]
    simp [eraseIdx_append_of_length_le]
  have hA : (deletion 1 l : Channel α).IsAdmissibleFor [z, []]
      [z ++ [c], ([] : List (List α)).flatten] := by
    refine (ignoresTime_deletion 1 l).isAdmissibleFor_iff.mpr
      ⟨by simpa using hz, rfl, fun s p hp hsp => ?_⟩
    simp only [length_cons, length_nil] at hsp
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
        (s = 0 ∧ p = 1) ∨ (s = 1 ∧ p = 1) ∨ (s = 0 ∧ p = 2) := by omega
    · simpa using hz
    · simpa using mem_outputs_deletion_self 1 l (WordSchema.fin ([] : List α))
    · simpa using hz
  have := (h [] ⟨[], by simp, rfl⟩ [c] z [] (z ++ [c]) hw (z ++ [c]) hw [] rfl (by simp)
    (by simpa using mem_outputs_deletion_self 1 l (WordSchema.fin (z ++ [c]))) nil_prefix hA).2
  obtain ⟨D, -, hD⟩ := mem_outputs_deletion.mp this
  simp [IsDeletion] at hD

end Channel

end Cslib.Language
