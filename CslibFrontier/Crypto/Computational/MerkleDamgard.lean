/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.CollisionResistant
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# The Merkle–Damgård transform

Given a keyed `2n → n` collision-resistant compression family
`h : List Bool → List Bool → List Bool`, the Merkle–Damgård transform ([BonehShoup2023],
Section 8.4, Figure 8.5) iterates `h k` over a sequence of `n`-bit blocks starting from a fixed
`n`-bit initialization vector (`0^n` here). [BonehShoup2023], Theorem 8.3 (printed p. 297), proves
the padded transform collision-resistant on messages of length at most a poly-bounded parameter
`L`, not on all bit strings; the one-bit-per-block `merkleDamgard` below covers all bit strings,
but it is not the transform of that theorem.

We formalize the transform and its collision-extraction reduction at two levels:

1. **Block-chain level (`merkleDamgardChain`, `extractChainCollision`)**:
   Iterating `h k` over a list of `n`-bit blocks produces an `n`-bit digest. Whenever two block
   lists `bs₁` and `bs₂` of `n`-bit blocks produce the same final digest under `merkleDamgardChain`
   and neither block list is a suffix of the other (`¬ (bs₁ <:+ bs₂) ∧ ¬ (bs₂ <:+ bs₁)`), scanning
   the compression inputs backward from the final step (`extractChainCollision`) deterministically
   finds a `2n`-bit collision `(x₁, x₂)` for `h k` in polynomial time. In particular, this covers
   both cases of the classical length-strengthened Merkle–Damgård proof ([BonehShoup2023],
   Theorem 8.3):
   * `isCollision_extractChainCollision_of_getLast?_ne`: the final (length-encoding) blocks of
     `bs₁` and `bs₂` differ;
   * `isCollision_extractChainCollision_of_length_eq`: `bs₁` and `bs₂` have the same number of
     blocks and `bs₁ ≠ bs₂`.
   Consequently, any polynomial-time suffix-free block encoding turns a `CompressionFamily` into a
   collision-resistant hash family (`CompressionFamily.collisionResistantOn_merkleDamgardChain`).

2. **Unrestricted bit-string level (`mdBlocks`, `merkleDamgard`, `extractMerkleDamgardCollision`)**:
   Encoding an arbitrary bit string `msg : List Bool` as the initial marker block `0^n` followed by
   one `n`-bit data block `1 ‖ b ‖ 0^{n-2}` per bit `b` of `msg` produces a suffix-free block
   encoding of **all** bit strings for every `n ≥ 2`, with no upper bound on message length.
   Iterating `h` over `mdBlocks k.length msg` yields
   `merkleDamgard h : List Bool → List Bool → List Bool`, which is collision-resistant on all
   arbitrary-length bit strings (`CompressionFamily.collisionResistant_merkleDamgard`,
   `CompressionFamily.hashFamily_merkleDamgard`).
   This is not textbook length-strengthened Merkle–Damgård, which packs `n` message bits into each
   block and ends with a length block: `merkleDamgard` spends one block, and so one compression
   call, per message bit. For the length-strengthened instance, see
   `CslibFrontier/Crypto/Computational/MerkleDamgard/LengthStrengthened.lean`.

## Main definitions

* `Cslib.Crypto.padOrTake`: fixed-width bit-string normalization to exact length `n`.
* `Cslib.Crypto.merkleDamgardChain`: block-level iterated compression
  `blocks.foldl (fun acc b => h k (acc ++ b)) iv`.
* `Cslib.Crypto.chainTraceStep`, `Cslib.Crypto.chainTrace`,
  `Cslib.Crypto.extractChainCollision`: polynomial-time backward scan extracting a `2n`-bit
  compression collision from colliding block chains.
* `Cslib.Crypto.mdEndBlock`, `Cslib.Crypto.mdDataBlock`, `Cslib.Crypto.mdBlocks`: suffix-free
  `n`-bit block encoding of arbitrary bit strings.
* `Cslib.Crypto.merkleDamgard`, `Cslib.Crypto.extractMerkleDamgardCollision`: domain-extended
  keyed hash family with one message bit per block (not length-strengthened), and its
  deterministic collision extractor.

## Main results

* `Cslib.Crypto.length_merkleDamgardChain`, `Cslib.Crypto.length_merkleDamgard`: digest length
  preservation.
* `Cslib.Crypto.computableInPolyTime_merkleDamgardChain`,
  `Cslib.Crypto.computableInPolyTime_merkleDamgard`: polynomial-time evaluation for block-encoded
  Merkle–Damgård chains.
* `Cslib.Crypto.isCollision_extractChainCollision_of_not_suffix`,
  `Cslib.Crypto.isCollision_extractChainCollision_of_getLast?_ne`,
  `Cslib.Crypto.isCollision_extractChainCollision_of_length_eq`: fundamental Merkle–Damgård chain
  collision extraction lemmas.
* `Cslib.Crypto.CompressionFamily.collisionResistantOn_merkleDamgardChain`: collision resistance
  for any polynomial-time suffix-free block encoding.
* `Cslib.Crypto.mdBlocks_suffix_iff`: suffix-freeness of `mdBlocks n` for `n ≥ 2`.
* `Cslib.Crypto.isCollision_extractMerkleDamgardCollision`: deterministic collision extraction for
  `merkleDamgard`.
* `Cslib.Crypto.CompressionFamily.collisionResistant_merkleDamgard`,
  `Cslib.Crypto.CompressionFamily.hashFamily_merkleDamgard`: any `2n → n` collision-resistant
  compression family yields an unrestricted collision-resistant hash family on `List Bool`, through
  the one-bit-per-block instance `merkleDamgard`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  Section 8.4 (Figure 8.5 and Theorem 8.3).
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020], Section 6.2.
-/

@[expose] public section

namespace Cslib.Crypto

open Turing.MultiTapeTM

/-! ### Fixed-width normalization -/

/-- Normalize a bit string to exact length `n` by right-padding with `false` or truncating.
On words already of length `n`, this is the identity. -/
def padOrTake (n : ℕ) (w : List Bool) : List Bool :=
  (w ++ List.replicate n false).take n

@[simp]
theorem length_padOrTake (n : ℕ) (w : List Bool) : (padOrTake n w).length = n := by
  enc_len [padOrTake, List.length_take]

@[simp]
theorem padOrTake_eq_self {n : ℕ} {w : List Bool} (hw : w.length = n) :
    padOrTake n w = w := by
  simp [padOrTake, hw]

/-- Normalizing a computed word to a computed unary length is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_padOrTake_comp
    {γ : Type} {encIn : γ ↪ List Bool} {n : γ → ℕ} {w : γ → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun a => padOrTake (n a) (w a)) encIn encBits :=
  (hw.bitsAppend ((ComputableInPolyTime.bitsReplicate false).comp hn)).bitsTakeWithInput hn

/-- Normalizing a word to unary length `n` is computable in plain polynomial time. -/
@[program_certificate]
theorem computableInPolyTime_padOrTake :
    ComputableInPolyTime (fun p : ℕ × List Bool => padOrTake p.1 p.2)
      (encProd encUnary encBits) encBits :=
  computableInPolyTime_padOrTake_comp (.fst _ _) (.snd _ _)

/-! ### Block-level Merkle–Damgård chain and collision extraction -/

/-- Block-level Merkle–Damgård iterated compression ([BonehShoup2023], Section 8.4, Figure 8.5):
starting from the initial chaining value `iv`, fold over `blocks` by feeding `acc ++ b` to
`h k` at each step. -/
def merkleDamgardChain (h : List Bool → List Bool → List Bool)
    (k iv : List Bool) (blocks : List (List Bool)) : List Bool :=
  blocks.foldl (fun acc b => h k (acc ++ b)) iv

@[simp]
theorem merkleDamgardChain_nil (h : List Bool → List Bool → List Bool) (k iv : List Bool) :
    merkleDamgardChain h k iv [] = iv := rfl

@[simp]
theorem merkleDamgardChain_cons (h : List Bool → List Bool → List Bool)
    (k iv b : List Bool) (blocks : List (List Bool)) :
    merkleDamgardChain h k iv (b :: blocks) =
      merkleDamgardChain h k (h k (iv ++ b)) blocks := rfl

@[simp]
theorem merkleDamgardChain_append (h : List Bool → List Bool → List Bool)
    (k iv : List Bool) (bs₁ bs₂ : List (List Bool)) :
    merkleDamgardChain h k iv (bs₁ ++ bs₂) =
      merkleDamgardChain h k (merkleDamgardChain h k iv bs₁) bs₂ :=
  List.foldl_append

theorem merkleDamgardChain_concat (h : List Bool → List Bool → List Bool)
    (k iv : List Bool) (blocks : List (List Bool)) (b : List Bool) :
    merkleDamgardChain h k iv (blocks ++ [b]) =
      h k (merkleDamgardChain h k iv blocks ++ b) :=
  List.foldl_concat _ _ _ _

/-- If the initial vector and every block have length `k.length`, and `h k` maps `2 * k.length`-bit
inputs to `k.length`-bit outputs, then `merkleDamgardChain` produces a `k.length`-bit digest. -/
theorem length_merkleDamgardChain {h : List Bool → List Bool → List Bool}
    {k iv : List Bool} {blocks : List (List Bool)}
    (hlen : ∀ x, x.length = 2 * k.length → (h k x).length = k.length)
    (hiv : iv.length = k.length)
    (hblocks : ∀ b ∈ blocks, b.length = k.length) :
    (merkleDamgardChain h k iv blocks).length = k.length := by
  induction blocks generalizing iv with
  | nil => exact hiv
  | cons b bs ih =>
    exact ih (hlen _ (by simp [hiv, hblocks b List.mem_cons_self]; omega))
      fun b' hb' => hblocks b' (List.mem_cons_of_mem _ hb')

/-- Single step of `chainTrace`: normalize the current chaining value and block to `k.length` bits,
compress their concatenation under `h k`, and prepend the `2 * k.length`-bit compression input to
the reverse-chronological trace. -/
def chainTraceStep (h : List Bool → List Bool → List Bool) (k : List Bool)
    (state : List Bool × List (List Bool)) (b : List Bool) :
    List Bool × List (List Bool) :=
  let x := padOrTake k.length state.1 ++ padOrTake k.length b
  (h k x, x :: state.2)

/-- Run the Merkle–Damgård block chain while recording, in reverse chronological order, the
`2n`-bit compression inputs fed to `h k` at each step. Each step normalizes the chaining value and
block to `k.length` bits via `padOrTake k.length`, which is the identity on valid `k.length`-bit
chains and guarantees polynomial state growth on all inputs. -/
def chainTrace (h : List Bool → List Bool → List Bool) (k iv : List Bool)
    (blocks : List (List Bool)) : List Bool × List (List Bool) :=
  blocks.foldl (chainTraceStep h k) (iv, [])

@[simp]
theorem chainTrace_nil (h : List Bool → List Bool → List Bool) (k iv : List Bool) :
    chainTrace h k iv [] = (iv, []) := rfl

/-- On valid `k.length`-bit chains, the first component of `chainTrace` agrees with
`merkleDamgardChain`. -/
private theorem fst_chainTrace_eq_merkleDamgardChain {h : List Bool → List Bool → List Bool}
    {k iv : List Bool} {blocks : List (List Bool)}
    (hlen : ∀ x, x.length = 2 * k.length → (h k x).length = k.length)
    (hiv : iv.length = k.length)
    (hblocks : ∀ b ∈ blocks, b.length = k.length) :
    (chainTrace h k iv blocks).1 = merkleDamgardChain h k iv blocks := by
  induction blocks using List.reverseRecOn with
  | nil => rfl
  | append_singleton bs b ih =>
    simp only [List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq] at hblocks
    rw [chainTrace, List.foldl_concat, ← chainTrace, merkleDamgardChain_concat]
    simp [chainTraceStep, ih hblocks.1, length_merkleDamgardChain hlen hiv hblocks.1, hblocks.2]

/-- Appending a `k.length`-bit block `b` to a valid chain prepends the final compression input
`merkleDamgardChain h k iv blocks ++ b` to the recorded trace. -/
private theorem snd_chainTrace_concat_of_length {h : List Bool → List Bool → List Bool}
    {k iv : List Bool} {blocks : List (List Bool)} {b : List Bool}
    (hlen : ∀ x, x.length = 2 * k.length → (h k x).length = k.length)
    (hiv : iv.length = k.length)
    (hblocks : ∀ b' ∈ blocks, b'.length = k.length)
    (hb : b.length = k.length) :
    (chainTrace h k iv (blocks ++ [b])).2 =
      (merkleDamgardChain h k iv blocks ++ b) :: (chainTrace h k iv blocks).2 := by
  rw [chainTrace, List.foldl_concat, ← chainTrace]
  simp [chainTraceStep, fst_chainTrace_eq_merkleDamgardChain hlen hiv hblocks,
    length_merkleDamgardChain hlen hiv hblocks, hb]

/-- Computing `chainTrace` is polynomial-time for any polynomial-time compression function `h`. -/
@[program_certificate]
theorem computableInPolyTime_chainTrace
    {h : List Bool → List Bool → List Bool}
    (hh : ComputableInPolyTime (fun p : List Bool × List Bool => h p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ k x, x.length = 2 * k.length → (h k x).length = k.length) :
    ComputableInPolyTime
      (fun p : List Bool × List Bool × List (List Bool) =>
        chainTrace h p.1 p.2.1 p.2.2)
      (encProd encBits (encProd encBits (encList encBits)))
      (encProd encBits (encList encBits)) := by
  refine ComputableInPolyTime.foldlWith_of_bounded_growth
    (encA := encBits) (encL := encList encBits) (encP := encBits)
    (encB := encProd encBits (encList encBits)) (step := chainTraceStep h)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt [chainTraceStep])
    (growth := fun a => 6 * a.1.length + 2) (by growth_poly) fun a state b _ => ?_
  have hxlen :
      (padOrTake a.1.length state.1 ++ padOrTake a.1.length b).length = 2 * a.1.length := by
    simp only [List.length_append, length_padOrTake]; omega
  enc_len [chainTraceStep, hlen a.1 _ hxlen, hxlen]

/-- Iterating a polynomial-time `2n → n` compression function over `0^n` and a polynomial-time
`n`-bit block encoder `encode` is computable in plain polynomial time. -/
theorem computableInPolyTime_merkleDamgardChain
    {h : List Bool → List Bool → List Bool}
    (encode : ℕ → List Bool → List (List Bool))
    (hh : ComputableInPolyTime (fun p : List Bool × List Bool => h p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ k x, x.length = 2 * k.length → (h k x).length = k.length)
    (hencode : ComputableInPolyTime (fun p : ℕ × List Bool => encode p.1 p.2)
      (encProd encUnary encBits) (encList encBits))
    (hblocks : ∀ n m, ∀ b ∈ encode n m, b.length = n) :
    ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        merkleDamgardChain h p.1 (List.replicate p.1.length false) (encode p.1.length p.2))
      (encProd encBits encBits) encBits := by
  have := computableInPolyTime_chainTrace hh hlen
  exact (by realize_ppt : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        (chainTrace h p.1 (List.replicate p.1.length false) (encode p.1.length p.2)).1)
      (encProd encBits encBits) encBits).of_enc_eq fun p => congrArg encBits
    (fst_chainTrace_eq_merkleDamgardChain (hlen p.1) List.length_replicate
      (hblocks p.1.length p.2)).symm

/-- Extract a candidate `2n`-bit collision `(x₁, x₂)` for `h k` from two block chains `bs₁` and
`bs₂` by scanning their compression inputs backward from the final step and returning the first
differing pair of inputs (or `([], [])` if none differ). -/
def extractChainCollision (h : List Bool → List Bool → List Bool)
    (k iv : List Bool) (bs₁ bs₂ : List (List Bool)) : List Bool × List Bool :=
  (((chainTrace h k iv bs₁).2.zip (chainTrace h k iv bs₂).2).find?
    (fun p => p.1 != p.2)).getD ([], [])

/-- Extracting a compression collision from two block chains is computable in plain polynomial
time. -/
@[program_certificate]
theorem computableInPolyTime_extractChainCollision
    {h : List Bool → List Bool → List Bool}
    (hh : ComputableInPolyTime (fun p : List Bool × List Bool => h p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ k x, x.length = 2 * k.length → (h k x).length = k.length) :
    ComputableInPolyTime
      (fun p : List Bool × List Bool × List (List Bool) × List (List Bool) =>
        extractChainCollision h p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encProd encBits (encProd encBits (encProd (encList encBits) (encList encBits))))
      (encProd encBits encBits) := by
  have := computableInPolyTime_chainTrace hh hlen
  realize_ppt [extractChainCollision]

/-- Stepping `extractChainCollision` from the right on two non-empty valid chains: if the final
compression inputs `x₁` and `x₂` differ, return `(x₁, x₂)`; otherwise peel the final blocks and
continue on the prefixes `bs₁` and `bs₂`. -/
private theorem extractChainCollision_concat_of_length {h : List Bool → List Bool → List Bool}
    {k iv : List Bool} {bs₁ bs₂ : List (List Bool)} {b₁ b₂ : List Bool}
    (hlen : ∀ x, x.length = 2 * k.length → (h k x).length = k.length)
    (hiv : iv.length = k.length)
    (hbs₁ : ∀ b ∈ bs₁, b.length = k.length) (hb₁ : b₁.length = k.length)
    (hbs₂ : ∀ b ∈ bs₂, b.length = k.length) (hb₂ : b₂.length = k.length) :
    extractChainCollision h k iv (bs₁ ++ [b₁]) (bs₂ ++ [b₂]) =
      let x₁ := merkleDamgardChain h k iv bs₁ ++ b₁
      let x₂ := merkleDamgardChain h k iv bs₂ ++ b₂
      if x₁ != x₂ then (x₁, x₂) else extractChainCollision h k iv bs₁ bs₂ := by
  simp only [extractChainCollision, snd_chainTrace_concat_of_length hlen hiv hbs₁ hb₁,
    snd_chainTrace_concat_of_length hlen hiv hbs₂ hb₂, List.zip_cons_cons, List.find?_cons]
  cases merkleDamgardChain h k iv bs₁ ++ b₁ != merkleDamgardChain h k iv bs₂ ++ b₂ <;> rfl

/-- **Fundamental Merkle–Damgård chain collision lemma (suffix-free form)**:
if `bs₁` and `bs₂` are lists of `k.length`-bit blocks such that neither is a suffix of the other
and `merkleDamgardChain h k iv bs₁ = merkleDamgardChain h k iv bs₂`, then
`extractChainCollision h k iv bs₁ bs₂` produces a valid `2 * k.length`-bit collision for `h k`. -/
theorem isCollision_extractChainCollision_of_not_suffix
    {h : List Bool → List Bool → List Bool} {k iv : List Bool}
    {bs₁ bs₂ : List (List Bool)}
    (hlen : ∀ x, x.length = 2 * k.length → (h k x).length = k.length)
    (hiv : iv.length = k.length)
    (hbs₁ : ∀ b ∈ bs₁, b.length = k.length)
    (hbs₂ : ∀ b ∈ bs₂, b.length = k.length)
    (hchain : merkleDamgardChain h k iv bs₁ = merkleDamgardChain h k iv bs₂)
    (hsuf₁ : ¬ (bs₁ <:+ bs₂))
    (hsuf₂ : ¬ (bs₂ <:+ bs₁)) :
    isCollision h validCompressionInput k.length k
      (extractChainCollision h k iv bs₁ bs₂).1
      (extractChainCollision h k iv bs₁ bs₂).2 = true := by
  induction bs₁ using List.reverseRecOn generalizing bs₂ with
  | nil => exact (hsuf₁ List.nil_suffix).elim
  | append_singleton bs₁' b₁ ih =>
    cases bs₂ using List.reverseRecOn with
    | nil => exact (hsuf₂ List.nil_suffix).elim
    | append_singleton bs₂' b₂ =>
      simp only [List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq] at hbs₁ hbs₂
      have hlen₁' := length_merkleDamgardChain hlen hiv hbs₁.1
      have hlen₂' := length_merkleDamgardChain hlen hiv hbs₂.1
      rw [extractChainCollision_concat_of_length hlen hiv hbs₁.1 hbs₁.2 hbs₂.1 hbs₂.2]
      dsimp only
      split_ifs with hne
      · simp only [isCollision_eq_true_iff, validCompressionInput_eq_true_iff]
        exact ⟨by simp [hlen₁', hbs₁.2]; omega, by simp [hlen₂', hbs₂.2]; omega, bne_iff_ne.mp hne,
          by simpa only [merkleDamgardChain_concat] using hchain⟩
      · obtain ⟨hchain', rfl⟩ :=
          List.append_inj (by simpa using hne) (hlen₁'.trans hlen₂'.symm)
        exact ih hbs₁.1 hbs₂.1 hchain'
          (fun ⟨p, hp⟩ => hsuf₁ ⟨p, by simp [← hp]⟩) (fun ⟨p, hp⟩ => hsuf₂ ⟨p, by simp [← hp]⟩)

/-- **Merkle–Damgård chain collision lemma (distinct final blocks, [BonehShoup2023], Theorem 8.3
Case 1)**: if two non-empty `k.length`-bit block chains `bs₁` and `bs₂` differ in their last block
(`bs₁.getLast? ≠ bs₂.getLast?`) and produce the same chain digest, then `extractChainCollision`
returns a `2 * k.length`-bit collision for `h k`. -/
theorem isCollision_extractChainCollision_of_getLast?_ne
    {h : List Bool → List Bool → List Bool} {k iv : List Bool}
    {bs₁ bs₂ : List (List Bool)}
    (hlen : ∀ x, x.length = 2 * k.length → (h k x).length = k.length)
    (hiv : iv.length = k.length)
    (hbs₁ : ∀ b ∈ bs₁, b.length = k.length)
    (hbs₂ : ∀ b ∈ bs₂, b.length = k.length)
    (hne₁ : bs₁ ≠ []) (hne₂ : bs₂ ≠ [])
    (hlast : bs₁.getLast? ≠ bs₂.getLast?)
    (hchain : merkleDamgardChain h k iv bs₁ = merkleDamgardChain h k iv bs₂) :
    isCollision h validCompressionInput k.length k
      (extractChainCollision h k iv bs₁ bs₂).1
      (extractChainCollision h k iv bs₁ bs₂).2 = true :=
  isCollision_extractChainCollision_of_not_suffix hlen hiv hbs₁ hbs₂ hchain
    (fun ⟨p, hp⟩ => hlast (hp ▸ (List.getLast?_append_of_ne_nil p hne₁).symm))
    (fun ⟨p, hp⟩ => hlast (hp ▸ List.getLast?_append_of_ne_nil p hne₂))

/-- **Merkle–Damgård chain collision lemma (equal block lengths, [BonehShoup2023], Theorem 8.3
Case 2)**: if two distinct `k.length`-bit block chains `bs₁ ≠ bs₂` of equal length
(`bs₁.length = bs₂.length`) produce the same chain digest, then `extractChainCollision` returns a
`2 * k.length`-bit collision for `h k`. -/
theorem isCollision_extractChainCollision_of_length_eq
    {h : List Bool → List Bool → List Bool} {k iv : List Bool}
    {bs₁ bs₂ : List (List Bool)}
    (hlen : ∀ x, x.length = 2 * k.length → (h k x).length = k.length)
    (hiv : iv.length = k.length)
    (hbs₁ : ∀ b ∈ bs₁, b.length = k.length)
    (hbs₂ : ∀ b ∈ bs₂, b.length = k.length)
    (hblen : bs₁.length = bs₂.length)
    (hne : bs₁ ≠ bs₂)
    (hchain : merkleDamgardChain h k iv bs₁ = merkleDamgardChain h k iv bs₂) :
    isCollision h validCompressionInput k.length k
      (extractChainCollision h k iv bs₁ bs₂).1
      (extractChainCollision h k iv bs₁ bs₂).2 = true := by
  refine isCollision_extractChainCollision_of_not_suffix hlen hiv hbs₁ hbs₂ hchain ?_ ?_ <;>
    rintro ⟨p, rfl⟩ <;> exact hne (by simp_all)

/-- **General suffix-free block-encoding Merkle–Damgård reduction**:
for any polynomial-time block encoder `encode : ℕ → List Bool → List (List Bool)` that maps valid
messages at parameter `n` (for all sufficiently large `n`) into suffix-free lists of `n`-bit
blocks, iterating a collision-resistant `CompressionFamily` over `encode k.length msg` yields a
collision-resistant hash family on `valid`. -/
theorem CompressionFamily.collisionResistantOn_merkleDamgardChain
    {h : List Bool → List Bool → List Bool} (hh : CompressionFamily h)
    (encode : ℕ → List Bool → List (List Bool))
    (valid : ℕ → List Bool → Bool)
    (hencode : ComputableInPolyTime
      (fun p : ℕ × List Bool => encode p.1 p.2)
      (encProd encUnary encBits) (encList encBits))
    (hblocks : ∀ᶠ n in Filter.atTop, ∀ m, valid n m = true →
      ∀ b ∈ encode n m, b.length = n)
    (hsuffix : ∀ᶠ n in Filter.atTop, ∀ m₁ m₂,
      valid n m₁ = true → valid n m₂ = true → m₁ ≠ m₂ →
      ¬ (encode n m₁ <:+ encode n m₂)) :
    CollisionResistantOn
      (fun k msg => merkleDamgardChain h k (List.replicate k.length false) (encode k.length msg))
      valid := by
  have := computableInPolyTime_extractChainCollision hh.polyTime hh.length_eq
  refine hh.collisionResistant.of_extract
    (fun n k m₁ m₂ =>
      extractChainCollision h k (List.replicate n false) (encode n m₁) (encode n m₂))
    (by realize_ppt) ?_
  filter_upwards [hblocks, hsuffix] with n hblk hsuf k hklen m₁ m₂ hcol
  rcases isCollision_eq_true_iff.mp hcol with ⟨hv₁, hv₂, hne, hdigest⟩
  subst hklen
  exact isCollision_extractChainCollision_of_not_suffix (hh.length_eq k) List.length_replicate
    (hblk m₁ hv₁) (hblk m₂ hv₂) hdigest (hsuf m₁ m₂ hv₁ hv₂ hne) (hsuf m₂ m₁ hv₂ hv₁ hne.symm)

/-! ### Prefix-tagged bit-block encoding and unrestricted Merkle–Damgård hash family -/

/-- The initial marker block `0^n` placed at the start of `mdBlocks n msg`. -/
def mdEndBlock (n : ℕ) : List Bool :=
  List.replicate n false

/-- Encode a single message bit `b` as an `n`-bit block `1 ‖ b ‖ 0^{n-2}` (truncated to `n` bits
when `n < 2`). For `n ≥ 2`, the leading tag bit `true` distinguishes every data block from
`mdEndBlock n`, and the second bit `b` distinguishes the two bit values. -/
def mdDataBlock (n : ℕ) (b : Bool) : List Bool :=
  (true :: b :: List.replicate (n - 2) false).take n

/-- Encode an arbitrary bit string `msg : List Bool` as a non-empty list of `n`-bit blocks:
the initial marker block `mdEndBlock n` followed by one `mdDataBlock n` per bit of `msg`.
Because `mdEndBlock n` starts with `false` and every `mdDataBlock n b` starts with `true`, no
distinct message encoding can be a suffix of another whenever `n ≥ 2`. Each block carries one
message bit, so this is not the textbook length-strengthened padding, which packs `n` message bits
into each block and ends with a length block. -/
def mdBlocks (n : ℕ) (msg : List Bool) : List (List Bool) :=
  mdEndBlock n :: msg.map (mdDataBlock n)

@[simp]
theorem length_mdEndBlock (n : ℕ) : (mdEndBlock n).length = n :=
  List.length_replicate

@[simp]
theorem length_mdDataBlock (n : ℕ) (b : Bool) : (mdDataBlock n b).length = n := by
  enc_len [mdDataBlock, List.length_take]

private theorem length_of_mem_mdBlocks {n : ℕ} {msg : List Bool} {b : List Bool}
    (hb : b ∈ mdBlocks n msg) : b.length = n := by
  simp only [mdBlocks, List.mem_cons, List.mem_map] at hb
  rcases hb with rfl | ⟨_, _, rfl⟩ <;> simp

/-- For `n ≥ 2`, `mdBlocks n m₁` is a suffix of `mdBlocks n m₂` if and only if `m₁ = m₂`. -/
theorem mdBlocks_suffix_iff {n : ℕ} (hn : 2 ≤ n) {m₁ m₂ : List Bool} :
    mdBlocks n m₁ <:+ mdBlocks n m₂ ↔ m₁ = m₂ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine ⟨fun ⟨p, hp⟩ => ?_, fun h => h ▸ List.suffix_refl _⟩
  rcases p with _ | ⟨_, p'⟩
  · simp only [mdBlocks, List.nil_append, List.cons.injEq, true_and] at hp
    exact List.map_injective_iff.mpr
      (fun _ _ h => by simpa [mdDataBlock] using congrArg (fun l => l.tail.head?) h) hp
  · simp only [mdBlocks, List.cons_append, List.cons.injEq] at hp
    obtain ⟨b, _, hb⟩ := List.mem_map.mp (hp.2 ▸ List.mem_append_right _ List.mem_cons_self)
    simpa [mdEndBlock, mdDataBlock, List.replicate_succ] using congrArg List.head? hb

private theorem not_suffix_mdBlocks {n : ℕ} (hn : 2 ≤ n) {m₁ m₂ : List Bool} (hne : m₁ ≠ m₂) :
    ¬ (mdBlocks n m₁ <:+ mdBlocks n m₂) :=
  mt (mdBlocks_suffix_iff hn).mp hne

/-- Encoding a bit string into `n`-bit Merkle–Damgård blocks is computable in plain polynomial
time. -/
@[program_certificate]
theorem computableInPolyTime_mdBlocks :
    ComputableInPolyTime (fun p : ℕ × List Bool => mdBlocks p.1 p.2)
      (encProd encUnary encBits) (encList encBits) := by
  realize_ppt [mdBlocks, mdEndBlock, mdDataBlock]

/-- **A Merkle–Damgård hash family with one message bit per block (`merkleDamgard`)**: hash an
arbitrary-length bit string `msg : List Bool` under key `k : List Bool` by iterating the `2n → n`
compression function `h k` over `mdBlocks k.length msg` from the initial vector `0^{k.length}`.
This is not textbook length-strengthened Merkle–Damgård: `mdBlocks` puts each message bit in its
own block after a marker block, so hashing `msg` costs `msg.length + 1` compression calls. -/
def merkleDamgard (h : List Bool → List Bool → List Bool) (k msg : List Bool) : List Bool :=
  merkleDamgardChain h k (List.replicate k.length false) (mdBlocks k.length msg)

/-- For any compression function `h` mapping `2 * k.length`-bit inputs to `k.length`-bit outputs,
`merkleDamgard h k msg` always has length `k.length`. -/
theorem length_merkleDamgard {h : List Bool → List Bool → List Bool}
    {k msg : List Bool}
    (hlen : ∀ x, x.length = 2 * k.length → (h k x).length = k.length) :
    (merkleDamgard h k msg).length = k.length :=
  length_merkleDamgardChain hlen List.length_replicate
    (fun _ hb => length_of_mem_mdBlocks hb)

/-- Evaluating `merkleDamgard h` is computable in plain polynomial time whenever `h` is computable
in polynomial time and compresses `2n`-bit inputs to `n`-bit digests. -/
@[program_certificate]
theorem computableInPolyTime_merkleDamgard
    {h : List Bool → List Bool → List Bool}
    (hh : ComputableInPolyTime (fun p : List Bool × List Bool => h p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ k x, x.length = 2 * k.length → (h k x).length = k.length) :
    ComputableInPolyTime (fun p : List Bool × List Bool => merkleDamgard h p.1 p.2)
      (encProd encBits encBits) encBits :=
  computableInPolyTime_merkleDamgardChain mdBlocks hh hlen computableInPolyTime_mdBlocks
    fun _ _ _ hb => length_of_mem_mdBlocks hb

/-- Deterministically extract a `2 * k.length`-bit compression collision for `h k` from two
messages `m₁, m₂ : List Bool` that collide under `merkleDamgard h k`. -/
def extractMerkleDamgardCollision (h : List Bool → List Bool → List Bool)
    (k m₁ m₂ : List Bool) : List Bool × List Bool :=
  extractChainCollision h k (List.replicate k.length false)
    (mdBlocks k.length m₁) (mdBlocks k.length m₂)

/-- Extracting a `2n`-bit compression collision from a `merkleDamgard h` collision is computable
in plain polynomial time. -/
@[program_certificate]
theorem computableInPolyTime_extractMerkleDamgardCollision
    {h : List Bool → List Bool → List Bool}
    (hh : ComputableInPolyTime (fun p : List Bool × List Bool => h p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ k x, x.length = 2 * k.length → (h k x).length = k.length) :
    ComputableInPolyTime
      (fun p : List Bool × List Bool × List Bool =>
        extractMerkleDamgardCollision h p.1 p.2.1 p.2.2)
      (encProd encBits (encProd encBits encBits))
      (encProd encBits encBits) := by
  have := computableInPolyTime_extractChainCollision hh hlen
  realize_ppt [extractMerkleDamgardCollision]

/-- Deterministic collision extraction for the one-bit-per-block encoding `mdBlocks`, by the
suffix-free argument used in the proof of [BonehShoup2023], Theorem 8.3 (Section 8.4, p. 297):
for any key `k` of length `≥ 2` and any two distinct messages `m₁ ≠ m₂` with
`merkleDamgard h k m₁ = merkleDamgard h k m₂`, `extractMerkleDamgardCollision h k m₁ m₂` outputs a
valid `2 * k.length`-bit collision `(x₁, x₂)` for `h k`. -/
theorem isCollision_extractMerkleDamgardCollision
    {h : List Bool → List Bool → List Bool} {k m₁ m₂ : List Bool}
    (hlen : ∀ x, x.length = 2 * k.length → (h k x).length = k.length)
    (hk : 2 ≤ k.length) (hne : m₁ ≠ m₂)
    (hcol : merkleDamgard h k m₁ = merkleDamgard h k m₂) :
    isCollision h validCompressionInput k.length k
      (extractMerkleDamgardCollision h k m₁ m₂).1
      (extractMerkleDamgardCollision h k m₁ m₂).2 = true :=
  isCollision_extractChainCollision_of_not_suffix hlen List.length_replicate
    (fun _ hb => length_of_mem_mdBlocks hb)
    (fun _ hb => length_of_mem_mdBlocks hb)
    hcol (not_suffix_mdBlocks hk hne) (not_suffix_mdBlocks hk hne.symm)

/-- Collision resistance of the one-bit-per-block domain extension `merkleDamgard`: if `h` is a
`2n → n` collision-resistant compression family (`CompressionFamily h`), then `merkleDamgard h` is
collision-resistant on all arbitrary-length bit strings (`List Bool`). This is not
[BonehShoup2023], Theorem 8.3 (Section 8.4, p. 297), whose length-strengthened transform packs `n`
message bits into each block and ends with a length block; that theorem is
`CompressionFamily.collisionResistant_lengthStrengthenedMD`. The proof follows its argument: the
encoding `mdBlocks` is suffix-free, so a digest collision yields a compression collision. -/
theorem CompressionFamily.collisionResistant_merkleDamgard
    {h : List Bool → List Bool → List Bool} (hh : CompressionFamily h) :
    CollisionResistant (merkleDamgard h) :=
  hh.collisionResistantOn_merkleDamgardChain mdBlocks (fun _ _ => true)
    computableInPolyTime_mdBlocks (.of_forall fun _ _ _ _ => length_of_mem_mdBlocks)
    ((Filter.eventually_ge_atTop 2).mono fun _ hn _ _ _ _ => not_suffix_mdBlocks hn)

/-- **Domain extension from compression families to unrestricted hash families**:
every `2n → n` collision-resistant `CompressionFamily h` induces a full-domain collision-resistant
`HashFamily (merkleDamgard h)` on arbitrary bit strings. -/
theorem CompressionFamily.hashFamily_merkleDamgard
    {h : List Bool → List Bool → List Bool} (hh : CompressionFamily h) :
    HashFamily (merkleDamgard h) where
  polyTime := computableInPolyTime_merkleDamgard hh.polyTime hh.length_eq
  length_eq k _ := length_merkleDamgard (hh.length_eq k)
  collisionResistant := hh.collisionResistant_merkleDamgard

end Cslib.Crypto
