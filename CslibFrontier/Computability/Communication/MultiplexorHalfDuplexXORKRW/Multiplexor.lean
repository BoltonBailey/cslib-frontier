/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Formula.KRW
public import CslibFrontier.Computability.Communication.KarchmerWigderson
public import CslibFrontier.Computability.Communication.Protocol
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Circuit.Boolean.KarchmerWigderson
import CslibFrontier.Computability.Communication.KRWCommon
import CslibFrontier.Computability.Communication.UniversalRelation
import CslibFrontier.Foundations.Data.Nat.Power
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith

/-!
# Multiplexor Relation `MuxRel`, Shared-Table Composition, and Meir's Completeness Reduction

Formalizes Or Meir's multiplexor relaxation of the Karchmer–Raz–Wigderson (KRW) program [Meir2020]:

* `MuxRel n` asks Alice (`(T, x)` with `tableFn n T x = true`) and Bob (`(T', y)` with
  `tableFn n T' y = false`) to output `j : Fin n` with `DiffersAt x y j` whenever `T = T'`.
  We prove `n - Nat.clog 2 (3 * n) ≤ CC(MuxRel n) ≤ n - 1 + Nat.clog 2 n` (for `n ≥ M₀`).
* `KWMuxCompose f n` composes `KW_f` with `MuxRel n` under a shared `n`-bit truth table `T`,
  bounded above by `formulaDepth (sharedMuxCompose f n)` and bounded below by both
  `formulaDepth f` and `CC(MuxRel n)` via direct outer/inner embeddings.
* Constructing an explicit multi-tape polynomial-time language `muxIterLang ∈ P encBits`
  evaluating `k`-fold `sharedMuxCompose`, we prove Meir's completeness theorem:
  `WeakMuxKRWConjecture → ∃ L ∈ P encBits, L ∉ NC 1`.

## Main definitions

* `Cslib.Communication.MuxRel`, `Cslib.Communication.KWMuxCompose`,
  `Cslib.Communication.sharedMuxCompose`, `Cslib.Communication.muxIterArity`,
  `Cslib.Communication.muxIterFn`, `Cslib.Communication.muxIterBlockSize`,
  `Cslib.Communication.muxIterDepthParam`, `Cslib.Communication.muxIterSlice`,
  `Cslib.Communication.muxIterLang`, `Cslib.Communication.WeakMuxKRWConjecture`: Meir's multiplexor
  relation, iterated polynomial-time language, and weak multiplexor KRW hypothesis [Meir2020].

## Main results

* `Cslib.Communication.ecomplexity_muxRel_le`,
  `Cslib.Communication.formulaDepth_le_ecomplexity_muxRel`,
  `Cslib.Communication.exists_sub_clog_le_ecomplexity_muxRel`: tight upper and Shannon lower bounds
  for `MuxRel n`.
* `Cslib.Communication.ecomplexity_kwMuxCompose_le_formulaDepth_sharedMuxCompose`,
  `Cslib.Communication.formulaDepth_le_ecomplexity_kwMuxCompose`,
  `Cslib.Communication.ecomplexity_muxRel_le_ecomplexity_kwMuxCompose_of_surjective`: outer/inner
  composition bounds and shared-table upper bound for `KWMuxCompose f n`.
* `Cslib.Communication.muxIterLang_mem_P`,
  `Cslib.Communication.muxIterLang_notMem_NC_one_of_weakMuxKRW`,
  `Cslib.Communication.exists_mem_P_notMem_NC_one_of_weakMuxKRW`: polynomial-time uniformity and
  Meir's completeness reduction to `P ⊄ NC¹` [Meir2020].

## References

* [M. Karchmer, R. Raz, and A. Wigderson, *Super-Logarithmic Depth Lower Bounds Via the Direct Sum
  in Communication Complexity*][KarchmerRazWigderson1995]
* [O. Meir, *Toward Better Depth Lower Bounds: Two Results on the Multiplexor Relation*][Meir2020]
-/

public section

namespace Cslib.Communication

open Cslib.BitString Cslib.BooleanFunction Cslib.Circuits.Boolean Cslib.Complexity
open Turing.MultiTapeTM
open scoped Cslib.Circuits

section Multiplexor

/-- **Multiplexor Karchmer–Wigderson relation `MuxRel n`** [Meir2020]: Alice holds `(T, x)` and Bob
holds `(T', y)`. Under the promise `T = T'`, `tableFn n T x = true`, and `tableFn n T' y = false`,
they must output a coordinate `j : Fin n` where `x j ≠ y j`. -/
def MuxRel (n : ℕ) (a b : BitString (2 ^ n) × BitString n) (j : Fin n) : Prop :=
  (a.1 = b.1 ∧ tableFn n a.1 a.2 = true ∧ tableFn n b.1 b.2 = false) → DiffersAt a.2 b.2 j

@[simp] theorem muxRel_iff {n : ℕ} {a b : BitString (2 ^ n) × BitString n} {j : Fin n} :
    MuxRel n a b j ↔
      ((a.1 = b.1 ∧ tableFn n a.1 a.2 = true ∧ tableFn n b.1 b.2 = false) → DiffersAt a.2 b.2 j) :=
  Iff.rfl

/-- Constructive depth upper bound for `MuxRel n` (`1 ≤ n`): ignore `T, T'` and solve
`UniversalRel (Fin n)` on `(x, y)` in at most `n - 1 + Nat.clog 2 n` bits. -/
theorem ecomplexity_muxRel_le {n : ℕ} (hn : 1 ≤ n) :
    Protocol.ecomplexity (MuxRel n) Set.univ Set.univ ≤ ((n - 1 + Nat.clog 2 n : ℕ) : ℕ∞) := by
  refine (Protocol.ecomplexity_le_depth
      (p := (universalRelUpperProtocol n hn).comap Prod.snd Prod.snd) ?_).trans <|
    Nat.cast_le.mpr <| (Protocol.depth_comap ..).trans_le (depth_universalRelUpperProtocol_le hn)
  intro a _ b _ ⟨hT, ha, hb⟩
  simpa only [Protocol.run_comap] using
    universalRel_iff.mp (solves_universalRelUpperProtocol hn a.2 trivial b.2 trivial) fun heq => by
      simp [hT, heq, hb] at ha

/-- Fixing `T = T' = tableOfFn g` embeds `KW_g` directly into `MuxRel n`, so
`formulaDepth g ≤ CC(MuxRel n)` for every `g : BooleanFunction n` (at `n = 0`, no protocol can
output `Fin 0`, so `CC(MuxRel 0) = ⊤`). -/
theorem formulaDepth_le_ecomplexity_muxRel {n : ℕ} (g : BooleanFunction n) :
    (formulaDepth g : ℕ∞) ≤ Protocol.ecomplexity (MuxRel n) Set.univ Set.univ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Protocol.le_ecomplexity_iff.mpr fun p _ =>
      Fin.elim0 (p.run (fun _ => false, Fin.elim0) (fun _ => false, Fin.elim0))
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  rw [formulaDepth_eq_ecomplexity g]
  exact ecomplexity_le_of_comap_map (fun x => (tableOfFn g, x)) (fun y => (tableOfFn g, y)) id
    fun x hx y hy _ hz =>
      hz trivial trivial ⟨rfl, by rwa [tableFn_tableOfFn], by rwa [tableFn_tableOfFn]⟩

/-- Shannon lower bound for `MuxRel n`: for all sufficiently large `n`,
`n - Nat.clog 2 (3 * n) ≤ CC(MuxRel n)`. -/
theorem exists_sub_clog_le_ecomplexity_muxRel :
    ∃ M₀ : ℕ, ∀ n ≥ M₀,
      ((n - Nat.clog 2 (3 * n) : ℕ) : ℕ∞) ≤
        Protocol.ecomplexity (MuxRel n) Set.univ Set.univ :=
  exists_hard_function_formulaDepth.imp fun _ hM n hn =>
    let ⟨g, hg⟩ := hM n hn
    (Nat.cast_le.mpr (Nat.sub_le_of_le_add hg)).trans (formulaDepth_le_ecomplexity_muxRel g)

/-- **Shared-table multiplexor composition `KWMuxCompose f n` (`KW_f ⋄_{KRW} MuxRel n`)**
[Meir2020]: Alice holds `(T, X)` and Bob holds `(T', Y)`. Under `T = T'`,
`f (i ↦ tableFn n T (X i)) = true`, and `f (i ↦ tableFn n T' (Y i)) = false`, they must output
`(i, j)` with `DiffersAt (X i) (Y i) j`. -/
def KWMuxCompose {m : ℕ} (f : BooleanFunction m) (n : ℕ)
    (a b : BitString (2 ^ n) × (Fin m → BitString n)) (out : Fin m × Fin n) : Prop :=
  (a.1 = b.1 ∧ f (fun i => tableFn n a.1 (a.2 i)) = true ∧
    f (fun i => tableFn n b.1 (b.2 i)) = false) →
    DiffersAt (a.2 out.1) (b.2 out.1) out.2

@[simp] theorem kwMuxCompose_iff {m : ℕ} {f : BooleanFunction m} {n : ℕ}
    {a b : BitString (2 ^ n) × (Fin m → BitString n)} {out : Fin m × Fin n} :
    KWMuxCompose f n a b out ↔
      ((a.1 = b.1 ∧ f (fun i => tableFn n a.1 (a.2 i)) = true ∧
        f (fun i => tableFn n b.1 (b.2 i)) = false) →
        DiffersAt (a.2 out.1) (b.2 out.1) out.2) :=
  Iff.rfl

/-- Boolean function `sharedMuxCompose f n : BooleanFunction (2 ^ n + m * n)` reading a `2 ^ n`-bit
truth table `T` followed by `m` blocks of `n` bits `X` and evaluating
`f (fun i => tableFn n T (block X i))`. -/
@[expose] def sharedMuxCompose {m : ℕ} (f : BooleanFunction m) (n : ℕ) :
    BooleanFunction (2 ^ n + m * n) :=
  fun w => f fun i => tableFn n (fstBits w) (BitString.block (sndBits w) i)

/-- Evaluating `sharedMuxCompose f n` on `Fin.append T X` applies `tableFn n T` to each `n`-bit
block of `X`. -/
@[simp] theorem sharedMuxCompose_append {m n : ℕ} (f : BooleanFunction m)
    (T : BitString (2 ^ n)) (X : BitString (m * n)) :
    sharedMuxCompose f n (Fin.append T X) = f fun i => tableFn n T (BitString.block X i) := by
  simp only [sharedMuxCompose, fstBits_append, sndBits_append]

/-- Every protocol for `KWMuxCompose f n` reduces to `formulaDepth (sharedMuxCompose f n)`:
restricting the KW protocol of `sharedMuxCompose f n` to equal truth tables `T = T'` forces the
differing bit to lie inside the `m * n`-bit block vector `X`. -/
theorem ecomplexity_kwMuxCompose_le_formulaDepth_sharedMuxCompose {m n : ℕ} (hm : 1 ≤ m)
    (hn : 1 ≤ n) (f : BooleanFunction m) :
    Protocol.ecomplexity (KWMuxCompose f n) Set.univ Set.univ ≤
      (formulaDepth (sharedMuxCompose f n) : ℕ∞) := by
  have : NeZero (2 ^ n + m * n) := ⟨by positivity⟩
  rw [formulaDepth_eq_ecomplexity (sharedMuxCompose f n)]
  let emb (a : BitString (2 ^ n) × (Fin m → BitString n)) := Fin.append a.1 (blocksEquiv.symm a.2)
  refine ecomplexity_le_of_comap_map emb emb
    (fun k => (finSumFinEquiv.symm k).elim (fun _ => (⟨0, hm⟩, ⟨0, hn⟩)) finProdFinEquiv.symm)
    fun a _ b _ k hk ⟨hT, ha, hb⟩ => ?_
  have hdiff : emb a k ≠ emb b k := hk (by simpa [emb] using ha) (by simpa [emb] using hb)
  obtain ⟨k₁ | k₂, rfl⟩ := finSumFinEquiv.surjective k
  · simp [emb, hT] at hdiff
  · simpa [emb, blocksEquiv_symm_apply, differsAt_iff] using hdiff

/-- **Direct outer-function embedding for `KWMuxCompose f n`**: for every `n : ℕ` and
`f : BooleanFunction m`, `formulaDepth f ≤ CC(KWMuxCompose f n)` by fixing `T` to the first-bit
projection and repeating each outer bit across its `n`-bit block (at `n = 0`, no protocol can
output `Fin m × Fin 0`, so `CC(KWMuxCompose f 0) = ⊤`). -/
theorem formulaDepth_le_ecomplexity_kwMuxCompose {m n : ℕ}
    (f : BooleanFunction m) :
    (formulaDepth f : ℕ∞) ≤ Protocol.ecomplexity (KWMuxCompose f n) Set.univ Set.univ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Protocol.le_ecomplexity_iff.mpr fun p _ =>
      Fin.elim0 (p.run (fun _ => false, fun _ => Fin.elim0) (fun _ => false, fun _ => Fin.elim0)).2
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [formulaDepth_eq_zero_of_arity_eq_zero rfl f]
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  rw [formulaDepth_eq_ecomplexity f]
  let T : BitString (2 ^ n) := tableOfFn (· ⟨0, hn⟩)
  exact ecomplexity_le_of_comap_map (fun u => (T, fun i _ => u i)) (fun v => (T, fun i _ => v i))
    Prod.fst fun u hu v hv _ h =>
      h trivial trivial ⟨rfl, by simpa [T] using hu, by simpa [T] using hv⟩

/-- Extract an oriented sensitive edge `(u₀, v₀)` agreeing off `i` with `f u₀ = true` and
`f v₀ = false` from sensitivity of `f` at `(w, i)`. -/
theorem exists_sensitive_pair {m : ℕ} (f : BooleanFunction m) (w : BitString m)
    {i : Fin m} (hsens : f (Function.update w i (!w i)) ≠ f w) :
    ∃ u₀ v₀ : BitString m,
      f u₀ = true ∧ f v₀ = false ∧ ∀ j : Fin m, j ≠ i → u₀ j = v₀ j := by
  cases hfw : f w
  · exact ⟨Function.update w i (!w i), w,
      Bool.eq_true_of_not_eq_false (hfw ▸ hsens), hfw, fun _ hj => Function.update_of_ne hj ..⟩
  · exact ⟨w, Function.update w i (!w i), hfw,
      Bool.eq_false_of_not_eq_true (hfw ▸ hsens), fun _ hj => (Function.update_of_ne hj ..).symm⟩

/-- Given a sensitive edge `(u₀, v₀, i₀)` of `f` (agreeing off `i₀`, with `f u₀ = true` and
`f v₀ = false`), construct embeddings `embA, embB` of `MuxRel n` inputs into `KWMuxCompose f n`
inputs placing the inner input in block `i₀` and filling all other blocks identically for both
players from the shared truth table, forcing every valid `KWMuxCompose f n` answer to return block
`i₀` and a differing bit of the embedded inner inputs. -/
theorem exists_kwMuxCompose_sensitiveEdge_embed {m n : ℕ} {f : BooleanFunction m}
    {u₀ v₀ : BitString m} {i₀ : Fin m}
    (hu₀ : f u₀ = true) (hv₀ : f v₀ = false)
    (hagree : ∀ j : Fin m, j ≠ i₀ → u₀ j = v₀ j) :
    ∃ embA embB : BitString (2 ^ n) × BitString n → BitString (2 ^ n) × (Fin m → BitString n),
      ∀ a b out,
        a.1 = b.1 → tableFn n a.1 a.2 = true → tableFn n b.1 b.2 = false →
        KWMuxCompose f n (embA a) (embB b) out →
        out.1 = i₀ ∧ DiffersAt a.2 b.2 out.2 := by
  classical
  have hu₀_ne : u₀ i₀ ≠ v₀ i₀ := fun heq => Bool.noConfusion <|
    hu₀.symm.trans <| (funext fun i => if hi : i = i₀ then hi ▸ heq else hagree i hi) ▸ hv₀
  let flipT (T : BitString (2 ^ n)) : BitString (2 ^ n) := fun k => (T k == u₀ i₀)
  let pick (T : BitString (2 ^ n)) (b : Bool) : BitString n :=
    if h : ∃ w, tableFn n T w = b then h.choose else 0
  let emb (u : BitString m) (p : BitString (2 ^ n) × BitString n) :=
    (flipT p.1, fun i => if i = i₀ then p.2 else pick (flipT p.1) (u i))
  refine ⟨emb u₀, emb v₀, fun a b out hT ha hb hout => ?_⟩
  have hA : tableFn n (flipT a.1) a.2 = u₀ i₀ := by
    rw [show tableFn n (flipT a.1) a.2 = (tableFn n a.1 a.2 == u₀ i₀) from rfl, ha, Bool.true_beq]
  have hB : tableFn n (flipT b.1) b.2 = v₀ i₀ := by
    rw [show tableFn n (flipT b.1) b.2 = (tableFn n b.1 b.2 == u₀ i₀) from rfl, hb]
    cases h1 : u₀ i₀ <;> cases h2 : v₀ i₀ <;> simp_all
  have hsurj (c : Bool) : ∃ w, tableFn n (flipT a.1) w = c :=
    if hc : c = u₀ i₀ then ⟨a.2, hc ▸ hA⟩
    else ⟨b.2, by rw [hT, hB]; cases c <;> cases h1 : u₀ i₀ <;> cases h2 : v₀ i₀ <;> simp_all⟩
  have hev (u : BitString m) (p : BitString (2 ^ n) × BitString n)
      (hp : tableFn n (flipT p.1) p.2 = u i₀) (hs : ∀ c, ∃ w, tableFn n (flipT p.1) w = c) :
      (fun i => tableFn n (emb u p).1 ((emb u p).2 i)) = u := funext fun i => by
    dsimp only [emb]
    split_ifs with hi
    · exact hi ▸ hp
    · simpa only [pick, hs (u i), ↓reduceDIte] using (hs (u i)).choose_spec
  have hres := hout ⟨congrArg flipT hT, (hev u₀ a hA hsurj).symm ▸ hu₀,
    (hev v₀ b hB fun c => hT ▸ hsurj c).symm ▸ hv₀⟩
  have hi0 : out.1 = i₀ := by_contra fun hne =>
    hres (congrFun (by simp [emb, hne, hT, hagree out.1 hne]) out.2)
  exact ⟨hi0, by simpa only [emb, hi0, ↓reduceIte] using hres⟩

/-- **Inner multiplexor embedding for `KWMuxCompose f n`**: for every surjective
`f : BooleanFunction m` and every `n : ℕ`, `CC(MuxRel n) ≤ CC(KWMuxCompose f n)` via a sensitive
edge `(u₀, v₀, i₀)` of `f`, placing the `MuxRel n` inputs in block `i₀` and filling all blocks
`i ≠ i₀` identically for both players from the shared truth table. -/
theorem ecomplexity_muxRel_le_ecomplexity_kwMuxCompose_of_surjective {m n : ℕ}
    {f : BooleanFunction m} (hf : Function.Surjective f) :
    Protocol.ecomplexity (MuxRel n) Set.univ Set.univ ≤
      Protocol.ecomplexity (KWMuxCompose f n) Set.univ Set.univ := by
  obtain ⟨a, i₀, hsens⟩ := BooleanFunction.exists_sensitive_coord_of_surjective hf
  have hflip : f (Function.update a i₀ (!a i₀)) ≠ f a := by
    cases ha : a i₀ <;> grind [Function.update_eq_self]
  obtain ⟨u₀, v₀, hu₀, hv₀, hagree⟩ := exists_sensitive_pair f a hflip
  obtain ⟨embA, embB, hspec⟩ := exists_kwMuxCompose_sensitiveEdge_embed (n := n) hu₀ hv₀ hagree
  exact ecomplexity_le_of_comap_map embA embB Prod.snd fun x _ y _ out hout ⟨hT, hx, hy⟩ =>
    (hspec x y out hT hx hy (hout trivial trivial)).2

/-- **Weak multiplexor KRW composition conjecture** [Meir2020]: there exist `ε > 0` and `c : ℝ`
such that for all surjective `f : BooleanFunction m` (`1 ≤ m`) and `1 ≤ n`,
`formulaDepth f + ε * n ≤ CC(KW_f ⋄_{KRW} MuxRel n) + c`.
This conjecture is open and is stated as a hypothesis, not an axiom. -/
@[expose] def WeakMuxKRWConjecture : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ c : ℝ, ∀ {m n : ℕ} (f : BooleanFunction m),
    1 ≤ m → 1 ≤ n → Function.Surjective f →
    (formulaDepth f : ℝ) + ε * (n : ℝ) ≤
      ((Protocol.ecomplexity (KWMuxCompose f n) Set.univ Set.univ).toNat : ℝ) + c

/-- Input arity of `k`-fold iterated shared-table multiplexor composition at block width `m`. -/
@[expose] def muxIterArity (m : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 ^ m + muxIterArity m k * m

@[simp] theorem muxIterArity_zero (m : ℕ) : muxIterArity m 0 = 1 := rfl

@[simp] theorem muxIterArity_succ (m k : ℕ) :
    muxIterArity m (k + 1) = 2 ^ m + muxIterArity m k * m := rfl

private theorem one_le_muxIterArity (m : ℕ) : ∀ k, 1 ≤ muxIterArity m k
  | 0 => le_rfl
  | _ + 1 => Nat.one_le_two_pow.trans (Nat.le_add_right _ _)

/-- `k`-fold iterated shared-table multiplexor composition `muxIterFn m k`. -/
@[expose] def muxIterFn (m : ℕ) : (k : ℕ) → BooleanFunction (muxIterArity m k)
  | 0 => fun x => x ⟨0, Nat.zero_lt_one⟩
  | k + 1 => sharedMuxCompose (muxIterFn m k) m

private theorem muxIterArity_le {m : ℕ} (hm : 2 ≤ m) (k : ℕ) :
    muxIterArity m k ≤ 2 * m ^ k * 2 ^ m := by
  suffices h : muxIterArity m k + 2 ^ m ≤ 2 * m ^ k * 2 ^ m from (Nat.le_add_right _ _).trans h
  induction k with
  | zero => simpa [muxIterArity_zero, two_mul] using Nat.one_le_two_pow (n := m)
  | succ k ih =>
    rw [muxIterArity_succ, pow_succ]
    nlinarith [Nat.one_le_two_pow (n := m)]

/-- Block arity `m(n) = ⌊log₂ n⌋ / 2` for `muxIterLang`. -/
@[expose] def muxIterBlockSize (n : ℕ) : ℕ := Nat.log 2 n / 2

/-- Iteration depth `k(n) = ⌊m(n) / (2 * (⌈log₂ m(n)⌉ + 1))⌋` for `muxIterLang`. -/
@[expose] def muxIterDepthParam (n : ℕ) : ℕ :=
  muxIterBlockSize n / (2 * (Nat.clog 2 (muxIterBlockSize n) + 1))

/-- Arity fit bound for `muxIterLang`: `muxIterArity (m n) (k n) ≤ n` for all `n ≥ 16`. -/
theorem muxIterArity_le_input {n : ℕ} (hn : 16 ≤ n) :
    muxIterArity (muxIterBlockSize n) (muxIterDepthParam n) ≤ n := by
  set m := muxIterBlockSize n
  set k := muxIterDepthParam n
  have hlog : 4 ≤ Nat.log 2 n := Nat.le_log_of_pow_le one_lt_two (by omega : 2 ^ 4 ≤ n)
  have hm2 : 2 ≤ m := (Nat.le_div_iff_mul_le two_pos).mpr hlog
  have h1 : (2 * (Nat.clog 2 m + 1)) * k ≤ m := Nat.mul_div_le m _
  have hmk : 2 * m ^ k ≤ 2 ^ m := calc
    2 * m ^ k ≤ 2 * (2 ^ Nat.clog 2 m) ^ k :=
      Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (Nat.le_pow_clog one_lt_two m) k)
    _ = 2 ^ (1 + Nat.clog 2 m * k) := by rw [← pow_mul, pow_add, pow_one]
    _ ≤ 2 ^ m := Nat.pow_le_pow_right two_pos (by nlinarith)
  calc muxIterArity m k ≤ 2 * m ^ k * 2 ^ m := muxIterArity_le hm2 k
    _ ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul_right _ hmk
    _ = 2 ^ (2 * m) := by rw [← pow_add, two_mul]
    _ ≤ n := two_pow_mul_log_div_le 2 (by omega)

/-- Slice `n` of the explicit iterated shared-table multiplexor language `muxIterLang`. -/
@[expose] def muxIterSlice (n : ℕ) : BooleanFunction n :=
  if hn : 16 ≤ n then
    let m := muxIterBlockSize n
    let k := muxIterDepthParam n
    have hb : muxIterArity m k ≤ n := muxIterArity_le_input hn
    fun w => muxIterFn m k fun i => w ⟨i.val, by omega⟩
  else
    fun _ => false

/-- Explicit polynomial-time iterated shared-table multiplexor language
`Language.ofSlices muxIterSlice` [Meir2020]. -/
@[expose] def muxIterLang : Language Bool :=
  Language.ofSlices muxIterSlice

/-- One bottom-up shared-table multiplexor evaluation step on raw bit lists. -/
private def muxIterListStep (m twoPowM : ℕ) (cur : List Bool) : List Bool :=
  let tbl := cur.take twoPowM
  let body := cur.drop twoPowM
  (listRows (body.length / m) m body).map fun row =>
    (tbl[boundedBinaryValue tbl.length row]?).getD false

private theorem muxIterListStep_ofFn {m j : ℕ} (hm : 0 < m)
    (x : BitString (muxIterArity m (j + 1))) :
    muxIterListStep m (2 ^ m) (List.ofFn x) =
      List.ofFn fun i : Fin (muxIterArity m j) =>
        tableFn m (fstBits (a := 2 ^ m) (b := muxIterArity m j * m) x)
          (BitString.block (sndBits (a := 2 ^ m) (b := muxIterArity m j * m) x) i) := by
  let T : BitString (2 ^ m) := fstBits (a := 2 ^ m) (b := muxIterArity m j * m) x
  let X : BitString (muxIterArity m j * m) := sndBits (a := 2 ^ m) (b := muxIterArity m j * m) x
  have htake : (List.ofFn x).take (2 ^ m) = List.ofFn T :=
    List.ext_getElem
      (by rw [List.length_take, List.length_ofFn, List.length_ofFn, muxIterArity_succ,
        Nat.min_eq_left (Nat.le_add_right _ _)])
      fun _ _ _ => (List.getElem_take ..).trans <|
        (List.getElem_ofFn ..).trans (List.getElem_ofFn (f := T) ..).symm
  have hdrop : (List.ofFn x).drop (2 ^ m) = List.ofFn X :=
    List.ext_getElem
      (by rw [List.length_drop, List.length_ofFn, List.length_ofFn, muxIterArity_succ,
        Nat.add_sub_cancel_left])
      fun _ _ _ => (List.getElem_drop ..).trans <|
        (List.getElem_ofFn ..).trans (List.getElem_ofFn (f := X) ..).symm
  simp only [muxIterListStep, htake, hdrop, List.length_ofFn, Nat.mul_div_cancel _ hm,
    listRows_ofFn, List.map_ofFn]
  refine congrArg List.ofFn <| funext fun i => ?_
  have hlt : binaryValue (List.ofFn (BitString.block X i)) < 2 ^ m := by
    simpa only [List.length_ofFn] using binaryValue_lt_two_pow (List.ofFn (BitString.block X i))
  simp [tableFn, boundedBinaryValue_eq, Nat.min_eq_right hlt.le, hlt, T, X]

private theorem iterate_muxIterListStep_ofFn {m : ℕ} (hm : 0 < m) :
    ∀ (k : ℕ) (x : BitString (muxIterArity m k)),
      (muxIterListStep m (2 ^ m))^[k] (List.ofFn x) = [muxIterFn m k x]
  | 0, x => List.ofFn_succ (f := (x : Fin 1 → Bool))
  | k + 1, x => by
      rw [Function.iterate_succ_apply, muxIterListStep_ofFn hm x]
      exact iterate_muxIterListStep_ofFn hm k _

private theorem muxIterSlice_ofList (w : List Bool) :
    muxIterSlice w.length (ofList w.length w) =
      let m := muxIterBlockSize w.length
      let k := muxIterDepthParam w.length
      if 16 ≤ w.length then
        (((muxIterListStep m (2 ^ m))^[k] (w.take (muxIterArity m k)))[0]?).getD false
      else false := by
  dsimp only
  rw [muxIterSlice]
  split_ifs with hn
  · have hmpos : 0 < muxIterBlockSize w.length :=
      Nat.div_pos ((by decide : 2 ≤ 4).trans (Nat.le_log_of_pow_le one_lt_two (by omega))) two_pos
    have hx := drop_take_ofList_eq_ofFn w (off := 0)
      (len := muxIterArity (muxIterBlockSize w.length) (muxIterDepthParam w.length))
      (by simpa only [zero_add] using muxIterArity_le_input hn)
    simp only [List.drop_zero, zero_add] at hx
    rw [hx, iterate_muxIterListStep_ofFn hmpos]
    rfl
  · rfl

/-- Parameters for the bounded arity recurrence in `muxIterLang_mem_P`: block size `m`, table
length `2 ^ m`, and input-length cap. -/
structure MuxArityPar where
  /-- Block width `m`. -/
  blockSize : ℕ
  /-- Truth-table length `2 ^ m`. -/
  tableSize : ℕ
  /-- Input-length cap `w.length + 1`. -/
  cap : ℕ

/-- Unary triple encoding of `MuxArityPar` as `(blockSize, (tableSize, cap))`. -/
public enc_structure encMuxArityPar : MuxArityPar where
  blockSize : encUnary,
  tableSize : encUnary,
  cap : encUnary

/-- Input to one `muxIterListStep`: block size `m`, table length `2 ^ m`, and current bit list. -/
structure MuxStepIn where
  /-- Block width `m`. -/
  blockSize : ℕ
  /-- Truth-table length `2 ^ m`. -/
  tableSize : ℕ
  /-- Current raw bit list. -/
  bits : List Bool

/-- Framing encoding of `MuxStepIn` as `(blockSize, (tableSize, bits))`. -/
public enc_structure encMuxStepIn : MuxStepIn where
  blockSize : encUnary,
  tableSize : encUnary,
  bits : encBits

private theorem iterate_arStep_eq_muxIterArity (w : List Bool) (hn : 16 ≤ w.length) :
    ((fun (p : MuxArityPar) (acc : ℕ) => min p.cap (p.tableSize + acc * p.blockSize))
      ⟨muxIterBlockSize w.length, 2 ^ muxIterBlockSize w.length, w.length + 1⟩)^[
        muxIterDepthParam w.length] 1 =
      muxIterArity (muxIterBlockSize w.length) (muxIterDepthParam w.length) := by
  have hm1 : 1 ≤ muxIterBlockSize w.length :=
    Nat.div_pos ((by decide : 2 ≤ 4).trans (Nat.le_log_of_pow_le one_lt_two (by omega))) two_pos
  have hmono : Monotone (muxIterArity (muxIterBlockSize w.length)) :=
    monotone_nat_of_le_succ fun j => (Nat.le_mul_of_pos_right _ hm1).trans (Nat.le_add_left _ _)
  suffices ∀ j ≤ muxIterDepthParam w.length,
      ((fun (p : MuxArityPar) (acc : ℕ) => min p.cap (p.tableSize + acc * p.blockSize))
        ⟨muxIterBlockSize w.length, 2 ^ muxIterBlockSize w.length, w.length + 1⟩)^[j] 1 =
        muxIterArity (muxIterBlockSize w.length) j from this _ le_rfl
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hj)]
    exact Nat.min_eq_right ((hmono hj).trans (Nat.le_succ_of_le (muxIterArity_le_input hn)))

/-- **Machine-checked polynomial-time uniformity (`muxIterLang ∈ P encBits`)**: `muxIterLang` is
decided in polynomial time on canonical multi-tape Turing machines. -/
theorem muxIterLang_mem_P : (muxIterLang : Set (List Bool)) ∈ P encBits := by
  have hm : ComputableInPolyTime (fun w : List Bool => muxIterBlockSize w.length)
      encBits encUnary := polyTime_log_div 2
  have h2m : ComputableInPolyTime (fun w : List Bool => 2 ^ muxIterBlockSize w.length)
      encBits encUnary := polyTime_two_pow_log_div 2
  have hk : ComputableInPolyTime (fun w : List Bool => muxIterDepthParam w.length)
      encBits encUnary := by
    polytime [muxIterDepthParam]
  let arStep (p : MuxArityPar) (acc : ℕ) : ℕ := min p.cap (p.tableSize + acc * p.blockSize)
  have harCap : ComputableInPolyTime
      (fun w : List Bool =>
        (arStep ⟨muxIterBlockSize w.length, 2 ^ muxIterBlockSize w.length, w.length + 1⟩)^[
          muxIterDepthParam w.length] 1)
      encBits encUnary :=
    ComputableInPolyTime.iterateWith (step := arStep) (by polytime) hk
      (by polytime) (by polytime [arStep]) (bound := fun w => w.length + 1)
      (PolyBounded.of_forall_le 1 1 fun _ => by simp [encBits_apply])
      fun w i _ => by
        cases i with
        | zero => simp [encUnary_apply]
        | succ _ =>
          simpa only [Function.iterate_succ_apply', encUnary_apply, List.length_replicate] using
            Nat.min_le_left _ _
  refine ofSlices_mem_P_of_iteratedHead muxIterSlice 16 (encProd encUnary encUnary) encBits
    (fun w => (muxIterBlockSize w.length, 2 ^ muxIterBlockSize w.length))
    (fun w => muxIterDepthParam w.length)
    (fun w => w.take ((arStep ⟨muxIterBlockSize w.length, 2 ^ muxIterBlockSize w.length,
      w.length + 1⟩)^[muxIterDepthParam w.length] 1))
    (fun p => muxIterListStep p.1 p.2) id (by polytime) hk (by polytime)
    (by polytime [muxIterListStep]) (by polytime) (fun w => w.length) PolyBounded.self
    (fun w i _ => ?_) fun w => by
      rw [muxIterSlice_ofList]
      by_cases hn : 16 ≤ w.length <;> simp [hn, arStep, iterate_arStep_eq_muxIterArity]
  simp only [encBits_apply]
  induction i with
  | zero => simp [List.length_take]
  | succ i ih =>
    simpa only [Function.iterate_succ_apply', muxIterListStep, List.length_map,
      length_listRows, List.length_drop] using
      ((Nat.div_le_self _ _).trans (Nat.sub_le _ _)).trans (ih (Nat.le_of_succ_le ‹_›))

/-- Unconditional restriction lower bound:
`formulaDepth (muxIterFn m k) ≤ formulaDepth (muxIterSlice n)`. -/
private theorem formulaDepth_muxIterFn_le_muxIterSlice {n : ℕ} (hn : 16 ≤ n) :
    formulaDepth (muxIterFn (muxIterBlockSize n) (muxIterDepthParam n)) ≤
      formulaDepth (muxIterSlice n) :=
  formulaDepth_le_of_literal_sub
    (fun i : Fin n => if h : i.val < muxIterArity (muxIterBlockSize n) (muxIterDepthParam n)
      then .input ⟨i.val, h⟩ else .const false)
    (fun i => by split_ifs <;> simp [binaryCost_const])
    fun x => by
      simp only [muxIterSlice, hn, ↓reduceDIte]
      exact congrArg _ <| funext fun i => by simp [i.isLt]

private theorem surjective_muxIterFn {m : ℕ} (hm : 1 ≤ m) :
    ∀ k : ℕ, Function.Surjective (muxIterFn m k)
  | 0 => fun b => ⟨fun _ => b, rfl⟩
  | k + 1 => fun b => by
      obtain ⟨u, hu⟩ := surjective_muxIterFn hm k b
      refine ⟨Fin.append (tableOfFn (· ⟨0, hm⟩)) (blocksEquiv.symm fun i _ => u i), ?_⟩
      simpa only [muxIterFn, sharedMuxCompose_append, block_blocksEquiv_symm,
        tableFn_tableOfFn] using hu

private theorem muxIterFn_depth_ge_of_weakMux {m : ℕ} (hm : 1 ≤ m) {ε c : ℝ}
    (hstep : ∀ {m' n' : ℕ} (f' : BooleanFunction m'),
      1 ≤ m' → 1 ≤ n' → Function.Surjective f' →
      (formulaDepth f' : ℝ) + ε * (n' : ℝ) ≤
        ((Protocol.ecomplexity (KWMuxCompose f' n') Set.univ Set.univ).toNat : ℝ) + c) :
    ∀ k : ℕ, (k : ℝ) * (ε * (m : ℝ) - c) ≤ (formulaDepth (muxIterFn m k) : ℝ)
  | 0 => by simp
  | k + 1 => by
      have ih := muxIterFn_depth_ge_of_weakMux hm hstep k
      have h1 := hstep (muxIterFn m k) (one_le_muxIterArity m k) hm (surjective_muxIterFn hm k)
      have h2 : _ ≤ formulaDepth (muxIterFn m (k + 1)) :=
        ENat.toNat_le_of_le_natCast (ecomplexity_kwMuxCompose_le_formulaDepth_sharedMuxCompose
          (one_le_muxIterArity m k) hm (muxIterFn m k))
      cast_linarith

/-- **Meir (CC 2020) Multiplexor Completeness (`WeakMuxKRWConjecture → muxIterLang ∉ NC¹`):**
assuming `WeakMuxKRWConjecture`, `muxIterLang` does not belong to non-uniform `NC 1` [Meir2020]. -/
theorem muxIterLang_notMem_NC_one_of_weakMuxKRW (hmux : WeakMuxKRWConjecture) :
    muxIterLang ∉ NC 1 := by
  obtain ⟨ε, hε, c, hstep⟩ := hmux
  refine notMem_NC_one_of_depth_amplification muxIterLang (β := 8) (c := c) hε fun M => ?_
  set t := max 6 (2 * M + 6)
  set n := 2 ^ (2 ^ (t + 1))
  have hlogn : Nat.log 2 n = 2 ^ (t + 1) := Nat.log_pow one_lt_two _
  have hm_eq : muxIterBlockSize n = 2 ^ t := by
    rw [muxIterBlockSize, hlogn, pow_succ, Nat.mul_div_cancel _ two_pos]
  have hk_gt : M < muxIterDepthParam n := by
    rw [muxIterDepthParam, hm_eq, Nat.clog_pow 2 t one_lt_two]
    have hsq := Nat.sq_le_two_pow (by omega : 4 ≤ t)
    have ht_ge : 2 * M + 6 ≤ t := le_max_right _ _
    exact Nat.lt_of_succ_le <| (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
  have hn16 : 16 ≤ n :=
    (by decide : 16 ≤ 2 ^ 2 ^ 2).trans <|
      Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (by omega))
  have h2le : 2 ≤ 2 ^ t := Nat.le_self_pow (by omega) 2
  refine ⟨n, muxIterDepthParam n, (2 ^ t : ℝ),
    by exact_mod_cast lt_of_lt_of_le (by omega) Nat.lt_two_pow_self.le,
    by exact_mod_cast hk_gt,
    by simpa only [hlogn, pow_succ] using
      (by cast_linarith : ((2 ^ t * 2 + 1 : ℕ) : ℝ) ≤ 8 * 2 ^ t), ?_⟩
  have hiter := (muxIterFn_depth_ge_of_weakMux (m := muxIterBlockSize n)
    (hm_eq.symm ▸ Nat.one_le_two_pow) hstep (muxIterDepthParam n)).trans <|
    (Nat.cast_le (α := ℝ)).mpr (formulaDepth_muxIterFn_le_muxIterSlice hn16)
  simpa only [muxIterLang, Language.slice_ofSlices, hm_eq, Nat.cast_pow, Nat.cast_ofNat] using hiter

/-- **Meir (CC 2020) Completeness Theorem (`WeakMuxKRWConjecture → P ⊄ NC¹`):**
assuming `WeakMuxKRWConjecture`, `muxIterLang ∈ P encBits` lies outside non-uniform `NC 1`
[Meir2020]. -/
theorem exists_mem_P_notMem_NC_one_of_weakMuxKRW (hmux : WeakMuxKRWConjecture) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ P encBits ∧ L ∉ NC 1 :=
  ⟨muxIterLang, muxIterLang_mem_P, muxIterLang_notMem_NC_one_of_weakMuxKRW hmux⟩

end Multiplexor

end Cslib.Communication
