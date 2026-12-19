/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.GeneratorReindex
public import CslibFrontier.Crypto.Computational.OneWay.CondEPPRG.Regularity
public import CslibFrontier.Probability.BitString.LinearHash
public import CslibFrontier.Probability.Entropy.BitString
import CslibFrontier.Computability.Probabilistic.LinearHash
import CslibFrontier.Foundations.Data.BitString.List.Injectivity
import CslibFrontier.Probability.PMF.UniformImage
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT

/-!
# Generator construction, leftover hash bounds, and conditional entropy preservation

Internal scaffolding for `CslibFrontier.Crypto.Computational.OneWay.CondEPPRG`:
configuration (`GenCfg`), deterministic generator (`GenCfg.fullGen`), conditioning seed sets
(`GenCfg.condSeedSet`), exact output factorization (`GenCfg.condOut_eq`), core two-hash
leftover-hash distance (`GenCfg.dist_coreLHLDist_unifCoreDist_le_of_gap`), and conditional Shannon
entropy preservation (`GenCfg.entropy_fullGen_condSeedSet_ge`).
-/

public section

namespace Cslib.Crypto.CondEPPRGInternal

open Probability Probability.PMF BitString Turing.MultiTapeTM
open scoped NNReal ENNReal

/-- Configuration bundling a fixed-output-length OWF `g`, output lengths `imgLen`, and
stretch/security parameters `(d, γCore, γ)`. -/
structure GenCfg where
  /-- Fixed-output-length one-way function. -/
  g : List Bool → List Bool
  /-- Output length of `g` on `k`-bit inputs. -/
  imgLen : ℕ → ℕ
  /-- Regularity-gap and leftover-hash security multiplier. -/
  d : ℕ
  /-- Upper-bound multiplier on the core Goldreich–Levin output count. -/
  γCore : ℕ
  /-- Target logarithmic stretch factor of the generator. -/
  γ : ℕ

/-- Binary encoding width $\lfloor \log_2 k \rfloor + 1$ for $r \in \{0, \dots, k\}$. -/
@[expose] def regWidth (k : ℕ) : ℕ := Nat.log 2 k + 1

private theorem lt_two_pow_regWidth {k r : ℕ} (hr : r ≤ k) : r < 2 ^ regWidth k := by
  rcases k.eq_zero_or_pos with rfl | hk
  · simp only [regWidth, Nat.log_zero_right, zero_add, pow_one]
    omega
  · exact lt_of_le_of_lt hr (Nat.lt_pow_succ_log_self Nat.one_lt_two k)

/-- `LinearHash.wordHash m` on `BitString` inputs agrees with `LinearHash.hash` on `m` rows. -/
theorem wordHash_ofFn_prefix {k m count : ℕ} (hm : m ≤ count)
    (matrix : BitString (count * k)) (x : BitString k) :
    LinearHash.wordHash m (List.ofFn matrix) (List.ofFn x) =
      List.ofFn (LinearHash.hash (block matrix ∘ Fin.castLE hm) x) := by
  rw [LinearHash.wordHash_eq_ofFn, block_ofList_prefix hm, ofList_ofFn]

namespace GenCfg

variable (cfg : GenCfg)

/-- Maximum Goldreich–Levin output count allocated in $h_2$ at core parameter $k$. -/
@[expose] def mMax (k : ℕ) : ℕ :=
  2 * (cfg.d * Nat.log 2 k) + cfg.γCore * Nat.log 2 k + Nat.log 2 k + 1
/-- Total number of rows in the second universal hash matrix $h_2$ at core parameter $k$. -/
@[expose] def h2Rows (k : ℕ) : ℕ := k + cfg.mMax k
/-- Core seed length at OWF input length $k$. -/
@[expose] def coreSeedLen (k : ℕ) : ℕ := regWidth k + k + k * cfg.imgLen k + cfg.h2Rows k * k
/-- Actual Goldreich–Levin bit count extracted at core parameter $k$ and seed length $n$. -/
@[expose] def mActual (k n : ℕ) : ℕ :=
  2 * (cfg.d * Nat.log 2 k) + Nat.log 2 k + 1 + cfg.γ * Nat.log 2 n
/-- Number of LHL bits extracted from $x$ by $h_2$ for regularity index $r$. -/
@[expose] def l2Val (k r : ℕ) : ℕ :=
  min (r - cfg.d * Nat.log 2 k) (k - 2 * (cfg.d * Nat.log 2 k))
/-- Number of LHL bits extracted from $g(x)$ by $h_1$ for regularity index $r$. -/
@[expose] def l1Val (k r : ℕ) : ℕ := (k - 2 * (cfg.d * Nat.log 2 k)) - cfg.l2Val k r
/-- Length of the LHL prefix of the generator output before the `mActual` bits. -/
@[expose] def lhlPrefixLen (k n : ℕ) : ℕ := n - (2 * (cfg.d * Nat.log 2 k) + Nat.log 2 k + 1)
/-- Core OWF input length selected by `GeneratorReindex.parameter` at seed length `n`. -/
abbrev param (n : ℕ) : ℕ := GeneratorReindex.parameter cfg.coreSeedLen n
/-- Finite `BitString` restriction of `cfg.g` at input length `k`. -/
@[expose] def fn (k : ℕ) (x : BitString k) : BitString (cfg.imgLen k) :=
  ofList (cfg.imgLen k) (cfg.g (List.ofFn x))
/-- Regularity bucket of `cfg.fn k` at index `r`. -/
noncomputable abbrev bucket {k : ℕ} (r : Fin (k + 1)) : Finset (BitString k) :=
  regularityBucket (cfg.fn k) r

attribute [scoped grind =] regWidth mMax h2Rows coreSeedLen mActual l2Val l1Val lhlPrefixLen

/-- Converting `cfg.fn k x` back to `List Bool` recovers `cfg.g (List.ofFn x)`. -/
theorem fn_ofFn (himgLen : ∀ x, (cfg.g x).length = cfg.imgLen x.length) {k : ℕ} (x : BitString k) :
    List.ofFn (cfg.fn k x) = cfg.g (List.ofFn x) :=
  ofFn_ofList (by simp only [himgLen, List.length_ofFn])

/-- `cfg.l1Val k r` is at most `k`. -/
theorem l1Val_le (k r : ℕ) : cfg.l1Val k r ≤ k := by grind
/-- `cfg.l2Val k r` is at most `cfg.h2Rows k`. -/
theorem l2Val_le_h2Rows (k r : ℕ) : cfg.l2Val k r ≤ cfg.h2Rows k := by grind

private theorem coreSeedLen_ge_succ (k : ℕ) : k + 1 ≤ cfg.coreSeedLen k := by grind

/-- Once `n ≥ cfg.coreSeedLen 0`, the selected core seed length fits within `n`. -/
theorem coreSeedLen_param_le {n : ℕ} (hn0 : cfg.coreSeedLen 0 ≤ n) :
    cfg.coreSeedLen (cfg.param n) ≤ n := GeneratorReindex.parameter_fits hn0

scoped grind_pattern coreSeedLen_param_le => cfg.coreSeedLen (cfg.param n)

/-- Total seed length `n` is strictly smaller than `cfg.coreSeedLen (cfg.param n + 1)`. -/
theorem lt_coreSeedLen_param_succ (n : ℕ) : n < cfg.coreSeedLen (cfg.param n + 1) :=
  GeneratorReindex.lt_length_succ_parameter cfg.coreSeedLen_ge_succ n

scoped grind_pattern lt_coreSeedLen_param_succ => cfg.coreSeedLen (cfg.param n + 1)

/-! ### Deterministic generator, seed packing, and output factorization -/

private def rawGen (z : List Bool) : List Bool :=
  let n := z.length
  let k := cfg.param n
  let w := regWidth k
  let r := boundedBinaryValue k (z.take w)
  let x := (z.drop w).take k
  let h1 := (z.drop (w + k)).take (k * cfg.imgLen k)
  let h2 := (z.drop (w + k + k * cfg.imgLen k)).take (cfg.h2Rows k * k)
  let pad := z.drop (cfg.coreSeedLen k)
  pad ++ h1 ++ LinearHash.wordHash (cfg.l1Val k r) h1 (cfg.g x) ++
    h2 ++ LinearHash.wordHash (cfg.l2Val k r + cfg.mActual k n) h2 x

/-- Deterministic conditional entropy-preserving generator normalized to length
`z.length + cfg.γ * Nat.log 2 z.length`. -/
def fullGen (z : List Bool) : List Bool :=
  let targetLen := z.length + cfg.γ * Nat.log 2 z.length
  (cfg.rawGen z ++ List.replicate targetLen false).take targetLen

/-- Exact output length of `cfg.fullGen z`. -/
@[scoped grind =]
theorem length_fullGen (z : List Bool) :
    (cfg.fullGen z).length = z.length + cfg.γ * Nat.log 2 z.length := by
  simp only [fullGen, List.length_take, List.length_append, List.length_replicate,
    min_eq_left (Nat.le_add_left _ _)]

/-- `cfg.fullGen` is computable in polynomial time whenever `cfg.g` and `cfg.imgLen` are. -/
theorem computableInPolyTime_fullGen
    (hg : ComputableInPolyTime cfg.g encBits encBits)
    (himgLen : ComputableInPolyTime cfg.imgLen encUnary encUnary) :
    ComputableInPolyTime cfg.fullGen encBits encBits := by
  have hcs : ComputableInPolyTime cfg.coreSeedLen encUnary encUnary := by
    realize_ppt [coreSeedLen, h2Rows, mMax, regWidth]
  realize_ppt [fullGen, rawGen, coreSeedLen, h2Rows, mMax, regWidth, mActual, l1Val, l2Val]

private abbrev RestTuple (k n : ℕ) :=
  BitString (k * cfg.imgLen k) × BitString (cfg.h2Rows k * k) × BitString (n - cfg.coreSeedLen k)

private def packSeedWords {k n : ℕ} (r : ℕ) (x : BitString k) : cfg.RestTuple k n → List Bool
  | (h1, h2, pad) =>
    binaryWord (regWidth k) r ++ List.ofFn x ++ List.ofFn h1 ++ List.ofFn h2 ++ List.ofFn pad

private theorem length_packSeedWords {k n r : ℕ} (hr : r ≤ k) (hfits : cfg.coreSeedLen k ≤ n)
    (x : BitString k) (rest : cfg.RestTuple k n) : (cfg.packSeedWords r x rest).length = n := by
  rcases rest with ⟨h1, h2, pad⟩
  have hrw := length_binaryWord (lt_two_pow_regWidth hr)
  simp only [packSeedWords, List.length_append, List.length_ofFn, hrw]
  grind

private theorem packSeedWords_injective {k n r : ℕ} :
    Function.Injective
      (fun p : BitString k × cfg.RestTuple k n => cfg.packSeedWords r p.1 p.2) := by
  rintro ⟨x, h1, h2, pad⟩ ⟨x', h1', h2', pad'⟩ h
  dsimp only [packSeedWords] at h
  obtain ⟨h, hpad⟩ := List.append_inj h (by simp only [List.length_append, List.length_ofFn])
  obtain ⟨h, hh2⟩ := List.append_inj h (by simp only [List.length_append, List.length_ofFn])
  obtain ⟨h, hh1⟩ := List.append_inj h (by simp only [List.length_append, List.length_ofFn])
  obtain ⟨_, hx⟩ := List.append_inj h rfl
  simp only [List.ofFn_inj] at hx hh1 hh2 hpad
  exact Prod.ext hx (Prod.ext hh1 (Prod.ext hh2 hpad))

private def packSeedEmb {k n r : ℕ} (hr : r ≤ k) (hfits : cfg.coreSeedLen k ≤ n) :
    BitString k × cfg.RestTuple k n ↪ BitString n :=
  ⟨fun p => ofList n (cfg.packSeedWords r p.1 p.2), fun p p' h =>
    cfg.packSeedWords_injective (ofList_injOn n (cfg.length_packSeedWords hr hfits p.1 p.2)
      (cfg.length_packSeedWords hr hfits p'.1 p'.2) h)⟩

private theorem fullGen_packSeedWords {k n r : ℕ} (hk : k = cfg.param n) (hr : r ≤ k)
    (hfits : cfg.coreSeedLen k ≤ n) (hk_2d : 2 * (cfg.d * Nat.log 2 k) ≤ k)
    (x : BitString k) (h1 : BitString (k * cfg.imgLen k))
    (h2 : BitString (cfg.h2Rows k * k)) (pad : BitString (n - cfg.coreSeedLen k)) :
    cfg.fullGen (cfg.packSeedWords r x (h1, h2, pad)) =
      List.ofFn pad ++ List.ofFn h1 ++
        LinearHash.wordHash (cfg.l1Val k r) (List.ofFn h1) (cfg.g (List.ofFn x)) ++
        List.ofFn h2 ++
        LinearHash.wordHash (cfg.l2Val k r + cfg.mActual k n) (List.ofFn h2) (List.ofFn x) := by
  subst hk
  have hu0 := length_binaryWord (lt_two_pow_regWidth hr)
  have hlen : (cfg.packSeedWords r x (h1, h2, pad)).length = n :=
    cfg.length_packSeedWords hr hfits x (h1, h2, pad)
  have hraw : cfg.fullGen (cfg.packSeedWords r x (h1, h2, pad)) =
      cfg.rawGen (cfg.packSeedWords r x (h1, h2, pad)) := by
    refine List.take_left' ?_
    simp only [rawGen, List.length_append, List.length_drop, List.length_take,
      LinearHash.length_wordHash, hlen]
    grind
  rw [hraw]
  unfold rawGen
  dsimp only
  rw [hlen]
  simp only [packSeedWords, List.append_assoc, coreSeedLen, ← List.drop_drop, List.drop_left' hu0,
    List.drop_left' List.length_ofFn, List.take_left' hu0, List.take_left' List.length_ofFn,
    boundedBinaryValue_eq, binaryValue_binaryWord, Nat.min_eq_right hr]

/-- Conditioning event $E_n \subseteq \mathrm{BitString}\; n$ built from `cfg.bucket (r k)`. -/
noncomputable def condSeedSet (r : ∀ k, Fin (k + 1)) (n : ℕ) : Finset (BitString n) :=
  let k := cfg.param n
  if hfits : cfg.coreSeedLen k ≤ n then
    (cfg.bucket (r k) ×ˢ (Finset.univ : Finset (cfg.RestTuple k n))).map
      (cfg.packSeedEmb (Nat.le_of_lt_succ (r k).isLt) hfits)
  else Finset.univ

/-- `cfg.condSeedSet r n` is nonempty when each regularity bucket is nonempty. -/
theorem condSeedSet_nonempty (r : ∀ k, Fin (k + 1))
    (hS : ∀ k, (cfg.bucket (r k)).Nonempty) (n : ℕ) : (cfg.condSeedSet r n).Nonempty := by
  unfold condSeedSet
  dsimp only
  split_ifs
  · exact Finset.map_nonempty.mpr ((hS _).product Finset.univ_nonempty)
  · exact Finset.univ_nonempty

/-- Conditional output distribution $G(U_n \mid E_n)$ at total seed length `n`. -/
noncomputable abbrev condOut (r : ∀ k, Fin (k + 1))
    (hS : ∀ k, (cfg.bucket (r k)).Nonempty) (n : ℕ) : PMF (List Bool) :=
  ((PMF.uniformOfFinset (cfg.condSeedSet r n) (cfg.condSeedSet_nonempty r hS n)).map
    List.ofFn).map cfg.fullGen

private theorem uniformOfFinset_product_univ {α β : Type*} [Fintype β] [Nonempty β]
    (s : Finset α) (hs : s.Nonempty) :
    PMF.uniformOfFinset (s ×ˢ (Finset.univ : Finset β)) (hs.product Finset.univ_nonempty) =
      (PMF.uniformOfFinset s hs).bind fun a => (PMF.uniformOfFintype β).map (a, ·) := by
  classical
  ext ⟨a, b⟩
  rw [bind_map_prodMk_apply]
  by_cases ha : a ∈ s
  · simp [PMF.uniformOfFinset_apply, PMF.uniformOfFintype_apply, ha,
      ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr hs.card_pos.ne'))
        (Or.inl (ENNReal.natCast_ne_top _))]
  · simp [PMF.uniformOfFinset_apply, ha]

/-- Output distribution `cfg.condOut r hS n` factors into independent `x`, `h1`, `h2`, and `pad`. -/
theorem condOut_eq (r : ∀ k, Fin (k + 1)) (hS : ∀ k, (cfg.bucket (r k)).Nonempty) {n : ℕ}
    (hfits : cfg.coreSeedLen (cfg.param n) ≤ n)
    (hk_2d : 2 * (cfg.d * Nat.log 2 (cfg.param n)) ≤ cfg.param n)
    (himgLen : ∀ x, (cfg.g x).length = cfg.imgLen x.length) :
    let k := cfg.param n
    cfg.condOut r hS n =
      (PMF.uniformOfFinset (cfg.bucket (r k)) (hS k)).bind fun x =>
        (PMF.uniformOfFintype (BitString (k * cfg.imgLen k))).bind fun h1 =>
          (PMF.uniformOfFintype (BitString (cfg.h2Rows k * k))).bind fun h2 =>
            (PMF.uniformOfFintype (BitString (n - cfg.coreSeedLen k))).map fun pad =>
              List.ofFn pad ++ List.ofFn h1 ++
                LinearHash.wordHash (cfg.l1Val k (r k).val) (List.ofFn h1)
                  (List.ofFn (cfg.fn k x)) ++
                List.ofFn h2 ++
                LinearHash.wordHash (cfg.l2Val k (r k).val + cfg.mActual k n)
                  (List.ofFn h2) (List.ofFn x) := by
  classical
  set k := cfg.param n
  have hpmf : PMF.uniformOfFinset (cfg.condSeedSet r n) (cfg.condSeedSet_nonempty r hS n) =
      (PMF.uniformOfFinset (cfg.bucket (r k) ×ˢ (Finset.univ : Finset (cfg.RestTuple k n)))
        ((hS k).product Finset.univ_nonempty)).map
          (cfg.packSeedEmb (Nat.le_of_lt_succ (r k).isLt) hfits) := by
    rw [PMF.map_uniformOfFinset_of_injOn _ _ (cfg.packSeedEmb _ _).injective.injOn]
    congr 1
    exact (dite_eq_left hfits).trans (Finset.map_eq_image ..)
  dsimp only [condOut]
  rw [hpmf, PMF.map_comp, PMF.map_comp, uniformOfFinset_product_univ (hs := hS k)]
  simp only [RestTuple, ← PMF.uniformOfFintype_prod, pmf_norm, Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun x => congrArg (PMF.bind _) (funext fun h1 =>
    congrArg (PMF.bind _) (funext fun h2 => congrArg (PMF.map · _) (funext fun pad => ?_))))
  rw [show List.ofFn (cfg.packSeedEmb (Nat.le_of_lt_succ (r k).isLt) hfits (x, h1, h2, pad)) =
      cfg.packSeedWords (r k).val x (h1, h2, pad) from
      ofFn_ofList (cfg.length_packSeedWords (Nat.le_of_lt_succ (r k).isLt) hfits x _),
    cfg.fullGen_packSeedWords rfl (Nat.le_of_lt_succ (r k).isLt) hfits hk_2d x h1 h2 pad,
    cfg.fn_ofFn himgLen x]

/-! ### Core leftover-hash tuple, statistical distance, and conditional entropy -/

/-- Core leftover-hash tuple `(h1, d1, h2, d2)` at core parameter `k` and index `rVal`. -/
abbrev CoreTuple (k rVal : ℕ) :=
  BitString (k * cfg.imgLen k) × BitString (cfg.l1Val k rVal) ×
    BitString (cfg.h2Rows k * k) × BitString (cfg.l2Val k rVal)

/-- Concatenate a padding word with the four flattened components of a `CoreTuple`. -/
@[expose] def packCoreWord {k rVal padLen : ℕ} (pad : BitString padLen) :
    cfg.CoreTuple k rVal → List Bool
  | (h1, d1, h2, d2) =>
    List.ofFn pad ++ List.ofFn h1 ++ List.ofFn d1 ++ List.ofFn h2 ++ List.ofFn d2

/-- Core leftover-hash tuple distribution on regularity bucket `cfg.bucket r`. -/
@[expose] noncomputable def coreLHLDist {k : ℕ} (r : Fin (k + 1)) (hS : (cfg.bucket r).Nonempty) :
    PMF (cfg.CoreTuple k r.val) := do
  let x ← PMF.uniformOfFinset (cfg.bucket r) hS
  let h1 ← PMF.uniformOfFintype (BitString (k * cfg.imgLen k))
  (PMF.uniformOfFintype (BitString (cfg.h2Rows k * k))).map fun h2 =>
    ⟨h1, LinearHash.hash (block h1 ∘ Fin.castLE (cfg.l1Val_le k r.val)) (cfg.fn k x),
      h2, LinearHash.hash (block h2 ∘ Fin.castLE (cfg.l2Val_le_h2Rows k r.val)) x⟩

/-- Ideal uniform core tuple distribution matching `cfg.coreLHLDist`. -/
noncomputable def unifCoreDist (k rVal : ℕ) : PMF (cfg.CoreTuple k rVal) := do
  let h1 ← PMF.uniformOfFintype (BitString (k * cfg.imgLen k))
  let d1 ← PMF.uniformOfFintype (BitString (cfg.l1Val k rVal))
  let h2 ← PMF.uniformOfFintype (BitString (cfg.h2Rows k * k))
  (PMF.uniformOfFintype (BitString (cfg.l2Val k rVal))).map fun d2 => ⟨h1, d1, h2, d2⟩

private theorem isTwoUniversal_block_prefix {n m count : ℕ} (h : m ≤ count) :
    IsTwoUniversal (PMF.uniformOfFintype (BitString (count * n)))
      (fun matrix => LinearHash.hash (block matrix ∘ Fin.castLE h)) := by
  refine IsUniversalHash.precompose_seed _ (blocksEquiv (m := count) (k := n))
    (hash := fun rows => LinearHash.hash (rows ∘ Fin.castLE h)) ?_
  rw [uniformOfFintype_map_equiv]
  exact LinearHash.isTwoUniversal_prefix h

/-- Fiber leftover-hash error bound under the regularity gap `r + cfg.d * Nat.log 2 k ≤ k`. -/
theorem sqrt_l2Val_fiber_le {k r : ℕ} {D c : ℝ} (hc : 0 ≤ c)
    (hgap : r + cfg.d * Nat.log 2 k ≤ k) (hD : (2 : ℝ) ^ r ≤ D) :
    (if cfg.l2Val k r = 0 then 0 else c * Real.sqrt ((2 : ℝ) ^ (cfg.l2Val k r) / D)) ≤
      c * Real.sqrt (1 / (2 : ℝ) ^ (cfg.d * Nat.log 2 k)) := by
  split_ifs with hm2
  · positivity
  · have hpow : (2 : ℝ) ^ r = (2 : ℝ) ^ (cfg.l2Val k r) * (2 : ℝ) ^ (cfg.d * Nat.log 2 k) := by
      rw [← pow_add]
      congr 1
      grind
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hc
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hD).trans_eq
      (by rw [hpow, div_mul_eq_div_div, div_self (by positivity)])

private theorem dist_seededHash_fiber_le {k : ℕ} (r : Fin (k + 1)) (hS : (cfg.bucket r).Nonempty)
    (hgap : r.val + cfg.d * Nat.log 2 k ≤ k) :
    haveI (x₀ : BitString k) : Nonempty {x : BitString k // cfg.fn k x = cfg.fn k x₀} := ⟨⟨x₀, rfl⟩⟩
    let side := PMF.uniformOfFinset (cfg.bucket r) hS
    let seed2 := PMF.uniformOfFintype (BitString (cfg.h2Rows k * k))
    dist (side.bind fun x₀ =>
        (seededHash seed2
          ((PMF.uniformOfFintype {x : BitString k // cfg.fn k x = cfg.fn k x₀}).map Subtype.val)
          (fun h2 x => LinearHash.hash (block h2 ∘ Fin.castLE (cfg.l2Val_le_h2Rows k r.val)) x)).map
          (x₀, ·))
      (side.bind fun x₀ =>
        (seed2.bind fun h2 =>
          (PMF.uniformOfFintype (BitString (cfg.l2Val k r.val))).map (h2, ·)).map (x₀, ·)) ≤
      Real.sqrt (1 / (2 : ℝ) ^ (cfg.d * Nat.log 2 k)) / 2 := by
  have (x₀ : BitString k) : Nonempty {x : BitString k // cfg.fn k x = cfg.fn k x₀} := ⟨⟨x₀, rfl⟩⟩
  intro side seed2
  by_cases hm2 : cfg.l2Val k r.val = 0
  · have : Subsingleton (BitString (cfg.l2Val k r.val)) :=
      ⟨fun _ _ => funext fun i => (hm2 ▸ i).elim0⟩
    simp only [seededHash_eq_uniform_of_subsingleton, dist_self]
    positivity
  · have hbound := cfg.sqrt_l2Val_fiber_le (c := 1 / 2) (by norm_num) hgap
      (le_rfl (a := (2 : ℝ) ^ r.val))
    rw [ite_eq_right hm2, one_div_mul_eq_div, one_div_mul_eq_div] at hbound
    refine ((isTwoUniversal_block_prefix (cfg.l2Val_le_h2Rows k r.val)).leftover_hash_conditional
      side _).trans ((div_le_div_of_nonneg_right (Real.sqrt_le_sqrt ?_) (by norm_num)).trans hbound)
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
      div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun x₀ _ => ?_).trans_eq
      (by rw [← Finset.sum_mul, PMF.sum_toReal side, one_mul])) (by positivity)
    by_cases hx₀ : x₀ ∈ cfg.bucket r
    · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      rw [collisionProbability_map_of_injective _ _ Subtype.val_injective,
        collisionProbability_uniform, ← Nat.card_eq_fintype_card, inv_eq_one_div, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast (card_fiber_of_mem_regularityBucket (cfg.fn k) r hx₀).1)
    · simp [side, PMF.uniformOfFinset_apply, hx₀]

/-- Statistical distance between `cfg.coreLHLDist` and `cfg.unifCoreDist` under a regularity gap. -/
theorem dist_coreLHLDist_unifCoreDist_le_of_gap {k : ℕ} (r : Fin (k + 1))
    (hS : (cfg.bucket r).Nonempty) (hdense : 2 ^ k ≤ (k + 1) * (cfg.bucket r).card)
    (hgap : r.val + cfg.d * Nat.log 2 k ≤ k) :
    dist (cfg.coreLHLDist r hS) (cfg.unifCoreDist k r.val) ≤
      Real.sqrt (2 * (k + 1 : ℝ) / (2 : ℝ) ^ (cfg.d * Nat.log 2 k)) := by
  have (x₀ : BitString k) : Nonempty {x : BitString k // cfg.fn k x = cfg.fn k x₀} := ⟨⟨x₀, rfl⟩⟩
  let side := PMF.uniformOfFinset (cfg.bucket r) hS
  let seed1 := PMF.uniformOfFintype (BitString (k * cfg.imgLen k))
  let seed2 := PMF.uniformOfFintype (BitString (cfg.h2Rows k * k))
  let unif2 :=
    seed2.bind fun h2 => (PMF.uniformOfFintype (BitString (cfg.l2Val k r.val))).map (h2, ·)
  let stepF : BitString k × (BitString (cfg.h2Rows k * k) × BitString (cfg.l2Val k r.val)) →
      PMF (cfg.CoreTuple k r.val) := fun (x, h2, d2) =>
    seed1.map fun h1 =>
      ⟨h1, LinearHash.hash (block h1 ∘ Fin.castLE (cfg.l1Val_le k r.val)) (cfg.fn k x), h2, d2⟩
  let midCore := (side.bind fun x₀ => unif2.map (x₀, ·)).bind stepF
  have h1 : dist (cfg.coreLHLDist r hS) midCore ≤
      Real.sqrt (2 * (k + 1 : ℝ) / (2 : ℝ) ^ (cfg.d * Nat.log 2 k)) / 2 := by
    rw [show cfg.coreLHLDist r hS = (side.bind fun x₀ => (seededHash seed2
        ((PMF.uniformOfFintype {x : BitString k // cfg.fn k x = cfg.fn k x₀}).map Subtype.val)
        (fun h2 x => LinearHash.hash (block h2 ∘ Fin.castLE (cfg.l2Val_le_h2Rows k r.val)) x)).map
        (x₀, ·)).bind stepF by
      conv_lhs => unfold coreLHLDist
      rw [← bind_regularityBucket_fiber_eq (cfg.fn k) r hS]
      simp only [pmf_norm, side, seededHash, stepF]
      congr 1
      funext x₀
      pmf_swap with h2 x h1
      simp only [x.property]]
    exact ((PMF.dist_bind_le _ _ stepF).trans (cfg.dist_seededHash_fiber_le r hS hgap)).trans <|
      div_le_div_of_nonneg_right
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) (by positivity))) (by norm_num)
  have h2 : dist midCore (cfg.unifCoreDist k r.val) ≤
      Real.sqrt (2 * (k + 1 : ℝ) / (2 : ℝ) ^ (cfg.d * Nat.log 2 k)) / 2 := by
    let mkPair (p1 : BitString (k * cfg.imgLen k) × BitString (cfg.l1Val k r.val)) :
        PMF (cfg.CoreTuple k r.val) := unif2.map fun (h2, d2) => ⟨p1.1, p1.2, h2, d2⟩
    rw [show midCore = (seededHash seed1 (side.map (cfg.fn k))
          (fun h1 y => LinearHash.hash (block h1 ∘ Fin.castLE (cfg.l1Val_le k r.val)) y)).bind
          mkPair by
        simp only [pmf_norm, midCore, stepF, seededHash, mkPair]
        pmf_swap,
      show cfg.unifCoreDist k r.val =
        (seed1.bind fun h1 => (PMF.uniformOfFintype (BitString (cfg.l1Val k r.val))).map
          (h1, ·)).bind mkPair by simp only [unifCoreDist, seed1, seed2, unif2, mkPair, pmf_norm]]
    refine (PMF.dist_bind_le _ _ mkPair).trans <|
      ((isTwoUniversal_block_prefix (cfg.l1Val_le k r.val)).leftover_hash_of_mass_le
        (side.map (cfg.fn k)) (mass_map_regularityBucket_le (cfg.fn k) r hS hdense)).trans ?_
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    refine div_le_div_of_nonneg_right (Real.sqrt_le_sqrt ?_) (by norm_num)
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have hpow : (2 : ℝ) ^ (cfg.l1Val k r.val) * (2 : ℝ) ^ r.val * (2 : ℝ) ^ (cfg.d * Nat.log 2 k) ≤
        (2 : ℝ) ^ k := by
      rw [← pow_add, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by grind)
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hpow (by positivity))
  linarith [dist_triangle (cfg.coreLHLDist r hS) midCore (cfg.unifCoreDist k r.val), h1, h2]

/-- Padding `cfg.unifCoreDist k rVal` and packing via `cfg.packCoreWord` is uniform. -/
theorem unifCoreDist_bind_pad_append (k rVal padLen : ℕ) :
    ((cfg.unifCoreDist k rVal).bind fun c =>
      (PMF.uniformOfFintype (BitString padLen)).map fun pad => cfg.packCoreWord pad c) =
      uniformList (padLen + k * cfg.imgLen k + cfg.l1Val k rVal + cfg.h2Rows k * k +
        cfg.l2Val k rVal) := by
  rw [uniformList_add, uniformList_add, uniformList_add, uniformList_add]
  simp only [uniformList, unifCoreDist, packCoreWord, pmf_norm]
  pmf_swap

/-- The LHL entropy-loss prefix budget is strictly smaller than `n` once `coreSeedLen k ≤ n`,
`1 ≤ k`, and `2 * (d * log₂ k) ≤ k`. -/
theorem lhlLoss_lt {k n : ℕ} (hfits : cfg.coreSeedLen k ≤ n) (hk1 : 1 ≤ k)
    (hk_2d : 2 * (cfg.d * Nat.log 2 k) ≤ k) :
    2 * (cfg.d * Nat.log 2 k) + Nat.log 2 k + 1 < n := by
  have : 2 * k ≤ cfg.h2Rows k * k := Nat.mul_le_mul_right k (by grind)
  have := Nat.log_le_self 2 k
  grind

/-- Conditional Shannon entropy lower bound for `cfg.fullGen` on `cfg.condSeedSet`. -/
theorem entropy_fullGen_condSeedSet_ge (r : ∀ k, Fin (k + 1))
    (hS : ∀ k, (cfg.bucket (r k)).Nonempty) {n : ℕ}
    (hfits : cfg.coreSeedLen (cfg.param n) ≤ n)
    (hk1 : 1 ≤ cfg.param n)
    (hk_2d : 2 * (cfg.d * Nat.log 2 (cfg.param n)) ≤ cfg.param n)
    (himgLen : ∀ x, (cfg.g x).length = cfg.imgLen x.length)
    (hdist : dist (cfg.coreLHLDist (r (cfg.param n)) (hS (cfg.param n)))
        (cfg.unifCoreDist (cfg.param n) (r (cfg.param n)).val) ≤
      1 / (cfg.lhlPrefixLen (cfg.param n) n : ℝ) ^ 2) :
    ((cfg.lhlPrefixLen (cfg.param n) n : ℝ) - 2) ≤
      PMF.entropy ((PMF.uniformOfFinset (cfg.condSeedSet r n)
        (cfg.condSeedSet_nonempty r hS n)).map fun x =>
          ofList (n + cfg.γ * Nat.log 2 n) (cfg.fullGen (List.ofFn x))) := by
  set k := cfg.param n
  let mLhl := cfg.lhlPrefixLen k n
  let D_lhl := (cfg.condOut r hS n).map fun y => ofList mLhl (y.take mLhl)
  let packWord (c : cfg.CoreTuple k (r k).val) :=
    (PMF.uniformOfFintype (BitString (n - cfg.coreSeedLen k))).map fun pad => cfg.packCoreWord pad c
  let packLHL c := (packWord c).map (ofList mLhl)
  have hloss := cfg.lhlLoss_lt hfits hk1 hk_2d
  have hlen : (n - cfg.coreSeedLen k) + k * cfg.imgLen k + cfg.l1Val k (r k).val +
      cfg.h2Rows k * k + cfg.l2Val k (r k).val = mLhl := by grind
  have hreal_lhl : D_lhl = (cfg.coreLHLDist (r k) (hS k)).bind packLHL := by
    dsimp only [D_lhl, coreLHLDist, packLHL, packWord]
    rw [cfg.condOut_eq r hS hfits hk_2d himgLen]
    simp only [pmf_norm]
    pmf_swap with x h1 h2 pad
    congr 2
    set u := List.ofFn pad ++ List.ofFn h1 ++
      LinearHash.wordHash (cfg.l1Val k (r k).val) (List.ofFn h1) (List.ofFn (cfg.fn k x)) ++
      List.ofFn h2
    rw [show mLhl = u.length + cfg.l2Val k (r k).val by
        simp only [u, List.length_append, List.length_ofFn, LinearHash.length_wordHash]
        exact hlen.symm,
      List.take_append, List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      show (LinearHash.wordHash (cfg.l2Val k (r k).val + cfg.mActual k n)
          (List.ofFn h2) (List.ofFn x)).take (cfg.l2Val k (r k).val) =
          LinearHash.wordHash (cfg.l2Val k (r k).val) (List.ofFn h2) (List.ofFn x) by
        simp only [LinearHash.wordHash, listRows, ← List.map_take, List.take_range,
          Nat.min_eq_left (Nat.le_add_right _ _)],
      wordHash_ofFn_prefix (cfg.l2Val_le_h2Rows k (r k).val)]
    dsimp only [u, packCoreWord]
    rw [wordHash_ofFn_prefix (cfg.l1Val_le k (r k).val)]
    rfl
  refine (entropy_ge_of_dist_uniform_le (by grind : 1 ≤ mLhl) D_lhl (by
    rw [hreal_lhl,
      show PMF.uniformOfFintype (BitString mLhl) = (cfg.unifCoreDist k (r k).val).bind packLHL by
        rw [show (cfg.unifCoreDist k (r k).val).bind packLHL =
              ((cfg.unifCoreDist k (r k).val).bind packWord).map (ofList mLhl) from
            (PMF.map_bind ..).symm,
          cfg.unifCoreDist_bind_pad_append, hlen, Cslib.BitString.uniformList_ofList]]
    exact (PMF.dist_bind_le _ _ packLHL).trans hdist)).trans ?_
  rw [show D_lhl = ((PMF.uniformOfFinset (cfg.condSeedSet r n)
      (cfg.condSeedSet_nonempty r hS n)).map fun x =>
        ofList (n + cfg.γ * Nat.log 2 n) (cfg.fullGen (List.ofFn x))).map
          fun y => ofList mLhl (List.ofFn y) by
    simp only [D_lhl, PMF.map_comp, Function.comp_def]
    refine congrArg (PMF.map · _) (funext fun x => ?_)
    rw [ofFn_ofList (by grind), BitString.ofList_take]]
  exact PMF.entropy_map_le _ _

end GenCfg

end Cslib.Crypto.CondEPPRGInternal
