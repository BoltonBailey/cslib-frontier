/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Inclusions
public import CslibFrontier.Computability.Complexity.Classes.PH.KarpLipton
public import CslibFrontier.Computability.Complexity.Classes.Sparse
public import CslibFrontier.Computability.Complexity.Classes.ZPP
public import CslibFrontier.Computability.MCSP.NP
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.Nondeterministic
import CslibFrontier.Computability.Complexity.Classes.NP.Closure
import CslibFrontier.Computability.Complexity.Classes.Padding
import CslibFrontier.Computability.Complexity.Problems.BoundedHalting
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Foundations.Data.BitString.ShortWords
import CslibFrontier.Tactic.PolyTime

/-!
# Structural consequences of hardness of MCSP

Murray and Williams [MurrayWilliams2017] derive consequences of polynomial-time many-one
reductions to the Minimum Circuit Size Problem (`Cslib.MCSP`).

**Circuit and table conventions.** The paper lists AND, OR and NOT gates of fan-in at most two
and orders inputs lexicographically [Murray and Williams, pp. 2, 7][MurrayWilliams2017].
Here constant gates are also allowed and count toward circuit size. A constant can therefore
cost one gate. Truth tables use `BitString.equivFin`, with input bit zero least significant.
For two inputs the order is `00, 10, 01, 11`. Reversing input wires preserves circuit size.

**Encoding convention.** Each reduction returns a valid `Cslib.MCSP.Instance`. Its encoding
delimits the full truth table and appends the threshold in binary, least significant bit first
(the empty suffix represents zero). The paper's binary format recovers the table boundary
from the total length and requires the first threshold bit to be one [Murray and Williams,
Section 2, p. 7][MurrayWilliams2017]. The results below use the library encoding throughout.
They do not prove a reduction between the two string formats.

1. **Collapse of `NEXP` to `EXP` under `EXP ⊆ P/poly`**
   (`Cslib.Complexity.EXP_eq_NEXP_of_sparseNP_reduces_MCSP_of_EXP_subset_PPoly`,
   [Murray and Williams, Section 4.1, Theorem 4.1, p. 13][MurrayWilliams2017]).
   It suffices that every sparse language in `NP` reduces to `MCSP`. For any problem `A ∈ NEXP`,
   take a language `Bpad ∈ NP` deciding `A` on exponentially padded inputs. Restrict it to words
   `z x` formed by framing `x` and appending exactly `2 ^ f x.length` ones, where `f n ≥ n`.
   At most `2 * (n + 1)` such words have length at most `n`, and a polynomial-time test recognizes
   the required format even on malformed inputs. Apply the reduction `R` to this sparse language.
   Reading bit `y` of `(R (z (enc a))).table` defines a problem in `EXP` on pairs `(enc a, y)`.
   This problem reduces in polynomial time to bounded halting on bit strings. The assumption
   `EXP ⊆ P/poly` gives circuits for bounded halting, and closure under the reduction gives
   circuits for the bit problem.
   Hardwiring `enc a` into the `P/poly` circuits bounds the circuit complexity of
   `(R (z (enc a))).function` by a fixed polynomial `s_bound |enc a|` on arity `m_bound |enc a|`.
   Consequently, membership of `R (z (enc a))` in `MCSP` depends only on the capped threshold
   `min (s_bound |enc a|) (R (z (enc a))).threshold`, and brute-force enumeration of all circuit
   certificates of that size (`Cslib.MCSP.boundedMCSPSearch`) takes time `2 ^ poly(|enc a|)` and
   decides `A` in `EXP`.
2. **Separation `EXP ⊈ NP ∩ P/poly` and `EXP ≠ ZPP`**
   (`Cslib.Complexity.not_EXP_subset_NP_inter_PPolyOn_of_MCSP_npHard`,
   `Cslib.Complexity.EXP_ne_NP_inter_PPolyOn_of_MCSP_npHard`,
   `Cslib.Complexity.not_EXP_subset_RP_of_MCSP_npHard`,
   `Cslib.Complexity.not_EXP_subset_ZPP_of_MCSP_npHard`,
   `Cslib.Complexity.EXP_ne_ZPP_of_MCSP_npHard`,
   [Murray and Williams, Section 1, Theorem 1.6, p. 5][MurrayWilliams2017]):
   Murray and Williams state Theorem 1.6 as:
   > "If `MCSP` is `NP`-hard under polynomial-time reductions, then `EXP ≠ NP ∩ P/poly`.
   > Consequently, `EXP ≠ ZPP`."

   Combining Theorem 4.1 with `NEXP ⊈ NP` (`Cslib.Complexity.not_NEXP_subset_NP`, proved in
   `CslibFrontier.Computability.Complexity.Classes.Hierarchy.Nondeterministic` by double-exponential
   padding from the deterministic time hierarchy) shows that `EXP ⊆ NP ∩ P/poly` (equivalently
   `EXP = NP ∩ P/poly`, since `NP ∩ P/poly ⊆ NP ⊆ EXP`) is impossible if `MCSP` is `NP`-hard.
   As an immediate corollary via `ZPP ⊆ RP ⊆ NP ∩ P/poly` (`RP_subset_NP`, `RP_subset_PPolyOn`),
   `NP`-hardness of `MCSP` under arbitrary polynomial-time many-one reductions implies `EXP ⊈ RP`
   and `EXP ≠ ZPP`.
3. **Karp–Lipton collapse from `MCSP ∈ P/poly`**
   (`Cslib.Complexity.NP_subset_PPolyOn_of_MCSP_npHard_of_mem_PPolyOn`,
   `Cslib.Complexity.PH_eq_SigmaP_two_of_MCSP_npHard_of_mem_PPolyOn`):
   If `MCSP` is both `NP`-hard and in `P/poly`, then `NP ⊆ P/poly` and the polynomial hierarchy
   collapses to `Σ₂`.

## Main definitions

* `Cslib.MCSP.boundedMCSPSearch`: brute-force circuit search up to a unary gate budget `S` and
  unary certificate-enumeration budget `K`.

## Main results

* `Cslib.MCSP.computableInPolyTime_boundedMCSPSearch`,
  `Cslib.MCSP.boundedMCSPSearch_eq_true_iff`,
  `Cslib.MCSP.boundedMCSPSearch_ofFn_eq_true_iff`: polynomial-time complexity and correctness of
  bounded circuit search.
* `Cslib.Complexity.EXP_eq_NEXP_of_sparseNP_reduces_MCSP_of_EXP_subset_PPoly`:
  Murray–Williams Theorem 4.1 under reductions from sparse NP languages.
* `Cslib.Complexity.not_EXP_subset_NP_inter_PPolyOn_of_MCSP_npHard`,
  `Cslib.Complexity.EXP_ne_NP_inter_PPolyOn_of_MCSP_npHard`: Murray–Williams Theorem 1.6
  (`EXP ≠ NP ∩ P/poly` from `NP`-hardness of `MCSP`).
* `Cslib.Complexity.not_EXP_subset_RP_of_MCSP_npHard`,
  `Cslib.Complexity.EXP_ne_RP_of_MCSP_npHard`,
  `Cslib.Complexity.not_EXP_subset_ZPP_of_MCSP_npHard`,
  `Cslib.Complexity.EXP_ne_ZPP_of_MCSP_npHard`: corollaries `EXP ⊈ RP` and `EXP ≠ ZPP` from
  `NP`-hardness of `MCSP`.
* `Cslib.Complexity.NP_subset_PPolyOn_of_MCSP_npHard_of_mem_PPolyOn`,
  `Cslib.Complexity.PH_eq_SigmaP_two_of_MCSP_npHard_of_mem_PPolyOn`: if `MCSP` is `NP`-hard and in
  `P/poly`, then `NP ⊆ P/poly` and `PH = Σ₂`.

## References

* [C. D. Murray, R. R. Williams, *On the (non) NP-hardness of computing circuit
  complexity*][MurrayWilliams2017]
-/

@[expose] public section

/-! ### Bounded brute-force certificate search for MCSP -/

namespace Cslib.MCSP

open Circuits Circuits.Boolean Turing.MultiTapeTM Complexity

/-- Certificate length is monotone in both the input arity and the gate budget. -/
private theorem certLength_mono {m₁ m₂ s₁ s₂ : ℕ} (hm : m₁ ≤ m₂) (hs : s₁ ≤ s₂) :
    certLength m₁ s₁ ≤ certLength m₂ s₂ := by
  unfold certLength
  gcongr

/-- Enumerating all bit strings of length `k ≤ Nat.log 2 (f a)` fits in a polynomial bound on
`g a` whenever `f a` is polynomially bounded in `g a`. -/
private theorem exists_polyBound_two_pow_mul {α : Type} {f g : α → ℕ} {c d : ℕ}
    (hf : ∀ a, f a ≤ c * (g a + 1) ^ d) :
    ∃ size : ℕ → ℕ, PolynomiallyBounded size ∧
      ∀ a k, k ≤ Nat.log 2 (f a) → 2 ^ k * (2 * k + 1) ≤ size (g a) := by
  refine ⟨fun L => 2 * (c * (L + 1) ^ d + 1) ^ 2, by fun_prop, fun a k hk => ?_⟩
  have hpow : 2 ^ k ≤ f a + 1 :=
    (Nat.pow_le_pow_right (by decide) hk).trans (Nat.pow_log_le_add_one 2 (f a))
  have hlin : 2 * k + 1 ≤ 2 * (f a + 1) := by
    have := Nat.log_le_self 2 (f a)
    omega
  have hfa := hf a
  calc 2 ^ k * (2 * k + 1) ≤ (f a + 1) * (2 * (f a + 1)) := Nat.mul_le_mul hpow hlin
    _ = 2 * (f a + 1) ^ 2 := by ring
    _ ≤ 2 * (c * (g a + 1) ^ d + 1) ^ 2 := by gcongr

/-- Check whether a truth table `T` of power-of-two length `2 ^ m` (where `m = Nat.log 2 T.length`;
lists whose length is not `2 ^ m`, including `[]`, are rejected) has a circuit of size at most `S`
by enumerating all certificates of length `min (certLength m S) (Nat.log 2 K)`. Because the
certificate length is capped at `Nat.log 2 K`, at most `K + 1` certificates are enumerated, so the
search runs in time polynomial in `T.length`, `S`, and `K` when `S` and `K` are given in unary. -/
def boundedMCSPSearch (T : List Bool) (S K : ℕ) : Bool :=
  let m := Nat.log 2 T.length
  let cLen := min (certLength m S) (Nat.log 2 K)
  decide (T.length = 2 ^ m) &&
    (BitString.enumList cLen).any fun u =>
      checkCertificate (fun y out => out == tableValue T y) m S u

/-- `boundedMCSPSearch` is computable in polynomial time when the truth table `T` is given as bits
and the gate budget `S` and enumeration budget `K` are given in unary. -/
@[fun_prop]
theorem computableInPolyTime_boundedMCSPSearch {γ : Type} {encIn : γ ↪ List Bool}
    {T : γ → List Bool} {S K : γ → ℕ}
    (hT : ComputableInPolyTime T encIn encBits)
    (hS : ComputableInPolyTime S encIn encUnary)
    (hK : ComputableInPolyTime K encIn encUnary) :
    ComputableInPolyTime (fun a => boundedMCSPSearch (T a) (S a) (K a)) encIn encBool := by
  let m (a : γ) : ℕ := Nat.log 2 (T a).length
  let cLen (a : γ) : ℕ := min (certLength (m a) (S a)) (Nat.log 2 (K a))
  have hm : ComputableInPolyTime m encIn encUnary := by polytime [m]
  have hcLen : ComputableInPolyTime cLen encIn encUnary := by polytime [cLen, certLength]
  obtain ⟨c_K, d_K, hK_len⟩ := hK.polyBounded_length.exists_le
  obtain ⟨size_enum, hsize_enum, hbudget_enum⟩ := exists_polyBound_two_pow_mul
    (f := K) (g := fun a => (encIn a).length) (by simpa using hK_len)
  obtain ⟨c_T, d_T, hT_len⟩ := hT.polyBounded_length.exists_le
  obtain ⟨size_T, hsize_T, hbudget_T⟩ := exists_polyBound_two_pow_mul
    (f := fun p : γ × List Bool => (T p.1).length)
    (g := fun p : γ × List Bool => (encProd encIn encBits p).length)
    fun p => (hT_len p.1).trans <|
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.add_le_add_right (length_le_encProd_left encIn encBits p) 1) d_T)
  have _ := computableInPolyTime_tableValue
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.decide_eq' (by polytime) (ComputableInPolyTime.binary_two_pow.comp hm))
    (ComputableInPolyTime.anyWithInput
      (ComputableInPolyTime.bitsEnumList hcLen hsize_enum fun a =>
        hbudget_enum a (cLen a) (Nat.min_le_right _ _))
      (computableInPolyTime_checkCertificate (by polytime) (by polytime) (by polytime)
        hsize_T (fun p => hbudget_T p (m p.1) le_rfl) (by polytime)))

/-- When `T` has length `2 ^ m` and the enumeration budget satisfies
`certLength m S ≤ Nat.log 2 K`, `boundedMCSPSearch T S K` returns `true` if and only if the
Boolean function represented by `T` has circuit complexity at most `S`. -/
theorem boundedMCSPSearch_eq_true_iff {m S K : ℕ} {T : List Bool} (hT : T.length = 2 ^ m)
    (hK : certLength m S ≤ Nat.log 2 K) :
    boundedMCSPSearch T S K = true ↔
      complexity interpretation (single (tableFunction m T)) ≤ S := by
  simp only [boundedMCSPSearch, hT, Nat.log_pow Nat.one_lt_two, decide_true, Bool.true_and,
    Nat.min_eq_left hK, List.any_eq_true, BitString.mem_enumList]
  constructor
  · rintro ⟨u, -, hu⟩
    obtain ⟨c, hcS, hall⟩ := exists_circuit_of_checkCertificate hu
    exact complexity_le_iff.2
      ⟨c, Circuit.computes_single_iff.2 fun y => beq_iff_eq.mp (hall y), hcS⟩
  · intro hcomp
    obtain ⟨c, hc, hsize⟩ := complexity_le_iff.1 hcomp
    obtain ⟨u, hu_len, hV⟩ := exists_checkCertificate_append
      (accept := fun y out => out == tableValue T y) hsize
      fun y => by simp [Circuit.computes_single_iff.1 hc y, tableFunction]
    exact ⟨u, hu_len, by simpa using hV []⟩

/-- On the truth table `List.ofFn x.table` of an `MCSP.Instance` `x`, when
`certLength x.arity S ≤ Nat.log 2 K`, `boundedMCSPSearch` decides whether `x.function` has
circuit complexity at most `S`. -/
theorem boundedMCSPSearch_ofFn_eq_true_iff (x : Instance) {S K : ℕ}
    (hK : certLength x.arity S ≤ Nat.log 2 K) :
    boundedMCSPSearch (List.ofFn x.table) S K = true ↔
      complexity interpretation (single x.function) ≤ S := by
  rw [boundedMCSPSearch_eq_true_iff List.length_ofFn hK,
    (funext (tableValue_ofFn x) : tableFunction x.arity (List.ofFn x.table) = x.function)]

end Cslib.MCSP

/-! ### Murray–Williams Theorem 4.1, Theorem 1.6, and Karp–Lipton consequences -/

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM Circuits Circuits.Boolean MCSP

/-- Canonical exponential padding has a sparse, polynomial-time recognizable range.
Cap the requested suffix length by the input length before writing it in unary. -/
private theorem canonicalPad_mem_P_inter_SPARSE {f : ℕ → ℕ}
    (hf : ComputableInPolyTime f encUnary encUnary) (hnf : ∀ n, n ≤ f n) :
    Set.range (fun x : List Bool => delimit x ++ List.replicate (2 ^ f x.length) true) ∈
      P encBits ∩ SPARSE encBits := by
  let z (x : List Bool) := delimit x ++ List.replicate (2 ^ f x.length) true
  constructor
  · let cap (w : List Bool) := min w.length (2 ^ f (undelimit w).length)
    have hc : ComputableInPolyTime cap encBits encUnary :=
      ComputableInPolyTime.binary_min_unary' (by polytime)
        (ComputableInPolyTime.binary_two_pow.comp (hf.comp (by polytime)))
    have _ : ComputableInPolyTime (fun w => List.replicate (cap w) true) encBits encBits :=
      hc.of_enc_eq fun _ => rfl
    let rebuild (w : List Bool) := delimit (undelimit w) ++ List.replicate (cap w) true
    have hr : ComputableInPolyTime rebuild encBits encBits := by polytime [rebuild]
    refine ⟨_, ComputableInPolyTime.decide_eq' hr .id', fun w => ?_⟩
    rw [decide_eq_true_eq]
    refine ⟨fun ⟨x, hx⟩ => hx ▸ by simp [rebuild, cap], fun he => ⟨undelimit w, ?_⟩⟩
    have hlen := congrArg List.length he
    simp only [rebuild, List.length_append, length_delimit, List.length_replicate, cap] at hlen
    simpa only [rebuild, cap, min_eq_right (by lia : 2 ^ f (undelimit w).length ≤ w.length)]
      using he
  · refine ⟨fun n => (n + 1) * 2, by fun_prop, fun n => ?_⟩
    have hsub : {w ∈ Set.range z | (encBits w).length ≤ n} ⊆
        ((BitString.shortWords (Nat.log 2 n)).image z : Finset (List Bool)) := by
      rintro _ ⟨⟨x, rfl⟩, hx⟩
      simp only [encBits_apply, z, List.length_append, List.length_replicate] at hx
      exact Finset.mem_image.mpr ⟨x, BitString.mem_shortWords.mpr
        ((hnf _).trans (Nat.le_log_of_pow_le (by decide) ((Nat.le_add_left _ _).trans hx))), rfl⟩
    refine (Set.encard_le_encard hsub).trans ?_
    rw [Set.encard_coe_eq_coe_finsetCard]
    exact Nat.cast_le.mpr (Finset.card_image_le.trans ((BitString.card_shortWords_lt _).le.trans
      (pow_succ 2 _ ▸ Nat.mul_le_mul_right _ (Nat.pow_log_le_add_one 2 n))))

/- Reverse inclusion in the proof of Murray–Williams Theorem 4.1.
[Murray and Williams, Section 4.1, p. 13][MurrayWilliams2017]. If every sparse NP language
reduces to MCSP and EXP has polynomial-size circuits, then NEXP is contained in EXP.
The reduction acts on bit strings. The conclusion applies to every instance encoding. -/
private theorem NEXP_subset_EXP_of_sparseNP_reduces_MCSP_of_EXP_subset_PPoly
    (hHard : ∀ B ∈ NP encBits ∩ SPARSE encBits,
      PolyTimeReducible encBits MCSP.encInstance B MCSP)
    (hEXP : EXP encBits ⊆ PPolyOn encBits)
    {α : Type} (enc : α ↪ List Bool) :
    NEXP enc ⊆ EXP enc := by
  intro A hA
  obtain ⟨k, hk⟩ := mem_NEXP_iff.mp hA
  obtain ⟨Bpad, hBpad, hABpad⟩ := exists_mem_NP_delimit_append_mem_iff_of_mem_NTIME hk
  let f (n : ℕ) : ℕ := n ^ (k + 1) + 1
  have hf : ComputableInPolyTime f encUnary encUnary := by polytime [f]
  have hnf (n : ℕ) : n ≤ f n := (Nat.le_self_pow (by omega) n).trans (Nat.le_succ _)
  let z (x : List Bool) : List Bool := delimit x ++ List.replicate (2 ^ f x.length) true
  obtain ⟨hzP, hzSparse⟩ := canonicalPad_mem_P_inter_SPARSE hf hnf
  obtain ⟨R, hR, hR_iff⟩ := hHard (Bpad ∩ Set.range z)
    ⟨inter_mem_NP hBpad (P_subset_NP hzP), mem_SPARSE_of_subset Set.inter_subset_right hzSparse⟩
  have hR_pair : ComputableInPolyTime (fun w => (List.ofFn (R w).table, (R w).threshold))
      encBits (encProd encBits encNat) := hR.of_enc_eq fun _ => rfl
  have _ := hR_pair.fst'
  have _ := hR_pair.snd'
  have _ := computableInPolyTime_tableValue
  have hB_bit : {q : List Bool × List Bool | tableValue (List.ofFn (R q.1).table) q.2 = true} ∈
      P (encProd encBits encBits) :=
    ⟨fun q => tableValue (List.ofFn (R q.1).table) q.2, by polytime, fun _ => Iff.rfl⟩
  obtain ⟨M, hM_PPoly, hM⟩ :=
    (BoundedHalting.polyTimeHard_EXP _ _
      (preimage_pad_prod_id_mem_EXP (enc := encBits) hB_bit hf)).mem_PPolyOn
      (hEXP BoundedHalting.mem_EXP)
  obtain ⟨c_R, d_R, hR_len⟩ := hR.polyBounded_length.exists_le
  obtain ⟨c_M, d_M, hM_size⟩ := polynomiallyBounded_iff_le.mp hM_PPoly
  let m_bound (n : ℕ) : ℕ := c_R + (f n + 2) * d_R
  let s_bound (n : ℕ) : ℕ := c_M * (2 * n + 1 + m_bound n + 1) ^ d_M + 2
  let g (n : ℕ) : ℕ := certLength (m_bound n) (s_bound n) + n
  have harity (x : List Bool) : (R (z x)).arity ≤ m_bound x.length := by
    have hzx : (z x).length + 1 ≤ 2 ^ (f x.length + 2) := by
      have : x.length + 1 ≤ 2 ^ f x.length :=
        Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right two_pos (hnf x.length))
      simp only [z, List.length_append, length_delimit, List.length_replicate, pow_add]
      omega
    exact (Nat.pow_le_pow_iff_right one_lt_two).mp <|
      ((MCSP.two_pow_le_length_encInstance _).trans (hR_len (z x))).trans <|
        (Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left hzx d_R)).trans_eq
          (by simp only [m_bound, ← pow_mul, ← pow_add])
  have hcomp_le (x : List Bool) :
      complexity interpretation (single (R (z x)).function) ≤ s_bound x.length := by
    have hc := complexity_le_of_append_take M (delimit x)
      (le_refl (R (z x)).arity) (f := (R (z x)).function) fun y => by
        rw [List.take_of_length_le (by simp)]
        simpa [tableValue_ofFn, encProd_apply] using hM (x, List.ofFn y)
    rw [length_delimit] at hc
    have := harity x
    refine hc.trans ((Nat.add_le_add_right (hM_size _) 2).trans ?_)
    dsimp only [s_bound]
    gcongr
  have _ : ComputableInPolyTime m_bound encUnary encUnary := by polytime [m_bound]
  have _ : ComputableInPolyTime s_bound encUnary encUnary := by polytime [s_bound]
  have hg : ComputableInPolyTime g encUnary encUnary := by polytime [g, certLength]
  let B_search : Set (List Bool × ℕ) :=
    {p | boundedMCSPSearch (List.ofFn (R p.1).table)
      (min (s_bound (undelimit p.1).length) (R p.1).threshold) p.2 = true}
  have hB_search : B_search ∈ P (encProd encBits encUnary) :=
    ⟨_, computableInPolyTime_boundedMCSPSearch (by polytime)
      (ComputableInPolyTime.binary_min_unary' (by polytime) (by polytime)) (by polytime),
      fun _ => Iff.rfl⟩
  refine (show A = (fun a => (z (enc a), 2 ^ g (enc a).length)) ⁻¹' B_search from ?_) ▸
    preimage_pad_prod_two_pow_mem_EXP hB_search hf hnf hg
  ext a
  set x := enc a
  set n := x.length
  have hcert : certLength (R (z x)).arity (min (s_bound n) (R (z x)).threshold) ≤
      Nat.log 2 (2 ^ g n) :=
    (Nat.log_pow Nat.one_lt_two (g n)).symm ▸
      (certLength_mono (harity x) (Nat.min_le_left _ _)).trans (Nat.le_add_right _ n)
  have hsearch : (z x, 2 ^ g n) ∈ B_search ↔ R (z x) ∈ MCSP := by
    simp only [B_search, Set.mem_ofPred_eq, z, undelimit_delimit_append, n,
      boundedMCSPSearch_ofFn_eq_true_iff (R (z x)) hcert, le_min_iff, MCSP.mem_iff]
    exact ⟨And.right, fun h => ⟨hcomp_le x, h⟩⟩
  have hpad : a ∈ A ↔ z x ∈ Bpad := (hABpad a _ <| List.length_replicate ▸
    Nat.pow_le_pow_right two_pos (by
      change n ^ k ≤ f n
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · cases k <;> simp [f, h0]
      · exact (Nat.pow_le_pow_right hpos (Nat.le_succ k)).trans (Nat.le_succ _))).symm
  exact (hpad.trans (by
    simpa only [Set.mem_inter_iff, Set.mem_range_self, and_true] using hR_iff (z x))).trans
    hsearch.symm

/-- **Murray–Williams Theorem 4.1** [Murray and Williams, Section 4.1, p. 13][MurrayWilliams2017].
If every sparse NP language reduces to MCSP in polynomial time and `EXP ⊆ P/poly`, then
`EXP = NEXP`. The paper counts members of each length. `SPARSE` counts members up to a length,
an equivalent convention since summing polynomial bounds preserves polynomial growth. -/
theorem EXP_eq_NEXP_of_sparseNP_reduces_MCSP_of_EXP_subset_PPoly
    (hHard : ∀ B ∈ NP encBits ∩ SPARSE encBits,
      PolyTimeReducible encBits MCSP.encInstance B MCSP)
    (hEXP : EXP encBits ⊆ PPolyOn encBits)
    {α : Type} (enc : α ↪ List Bool) :
    EXP enc = NEXP enc :=
  EXP_subset_NEXP.antisymm
    (NEXP_subset_EXP_of_sparseNP_reduces_MCSP_of_EXP_subset_PPoly hHard hEXP enc)

/-- **Murray–Williams Theorem 1.6 (`EXP ⊈ NP ∩ P/poly`)**
[Murray and Williams, Section 1, Theorem 1.6, p. 5][MurrayWilliams2017]:
> "If `MCSP` is `NP`-hard under polynomial-time reductions, then `EXP ≠ NP ∩ P/poly`.
> Consequently, `EXP ≠ ZPP`."

Since `NP ∩ P/poly ⊆ NP ⊆ EXP`, `EXP ≠ NP ∩ P/poly` is equivalent to
`¬ (EXP encBits ⊆ NP encBits ∩ PPolyOn encBits)`. -/
theorem not_EXP_subset_NP_inter_PPolyOn_of_MCSP_npHard
    (hHard : NPHard MCSP.encInstance MCSP) :
    ¬ (EXP encBits ⊆ NP encBits ∩ PPolyOn encBits) :=
  fun h => not_NEXP_subset_NP
    ((NEXP_subset_EXP_of_sparseNP_reduces_MCSP_of_EXP_subset_PPoly
      (fun B hB => hHard encBits B hB.1) (fun _ hA => (h hA).2) encBits).trans
      fun _ hA => (h hA).1)

/-- **Murray–Williams Theorem 1.6 (`EXP ≠ NP ∩ P/poly`)**
[Murray and Williams, Section 1, Theorem 1.6, p. 5][MurrayWilliams2017]:
> "If `MCSP` is `NP`-hard under polynomial-time reductions, then `EXP ≠ NP ∩ P/poly`.
> Consequently, `EXP ≠ ZPP`." -/
theorem EXP_ne_NP_inter_PPolyOn_of_MCSP_npHard
    (hHard : NPHard MCSP.encInstance MCSP) :
    EXP encBits ≠ NP encBits ∩ PPolyOn encBits :=
  fun h => not_EXP_subset_NP_inter_PPolyOn_of_MCSP_npHard hHard h.le

/-- Corollary of **Murray–Williams Theorem 1.6** (`not_EXP_subset_NP_inter_PPolyOn_of_MCSP_npHard`)
[Murray and Williams, Section 1, Theorem 1.6, p. 5][MurrayWilliams2017]: if `MCSP` is `NP`-hard
under arbitrary polynomial-time many-one reductions, then `EXP ⊈ RP`, via `RP ⊆ NP`
(`RP_subset_NP`) and `RP ⊆ BPP ⊆ P/poly` (`RP_subset_PPolyOn`). -/
theorem not_EXP_subset_RP_of_MCSP_npHard
    (hHard : NPHard MCSP.encInstance MCSP) :
    ¬ (EXP encBits ⊆ RP encBits) :=
  fun h => not_EXP_subset_NP_inter_PPolyOn_of_MCSP_npHard hHard
    fun _ hA => ⟨RP_subset_NP (h hA), RP_subset_PPolyOn (h hA)⟩

/-- If `MCSP` is `NP`-hard, then `EXP ≠ RP`. -/
theorem EXP_ne_RP_of_MCSP_npHard
    (hHard : NPHard MCSP.encInstance MCSP) :
    EXP encBits ≠ RP encBits :=
  fun h => not_EXP_subset_RP_of_MCSP_npHard hHard h.le

/-- **Murray–Williams Theorem 1.6 (`EXP ⊈ ZPP`)**
[Murray and Williams, Section 1, Theorem 1.6, p. 5][MurrayWilliams2017]: if `MCSP` is `NP`-hard,
then `EXP ⊈ ZPP`. -/
theorem not_EXP_subset_ZPP_of_MCSP_npHard
    (hHard : NPHard MCSP.encInstance MCSP) :
    ¬ (EXP encBits ⊆ ZPP encBits) :=
  fun h => not_EXP_subset_RP_of_MCSP_npHard hHard (h.trans ZPP_subset_RP)

/-- **Murray–Williams Theorem 1.6 (`EXP ≠ ZPP`)**
[Murray and Williams, Section 1, Theorem 1.6, p. 5][MurrayWilliams2017]:
> "If `MCSP` is `NP`-hard under polynomial-time reductions, then `EXP ≠ NP ∩ P/poly`.
> Consequently, `EXP ≠ ZPP`." -/
theorem EXP_ne_ZPP_of_MCSP_npHard
    (hHard : NPHard MCSP.encInstance MCSP) :
    EXP encBits ≠ ZPP encBits :=
  fun h => not_EXP_subset_ZPP_of_MCSP_npHard hHard h.le

/-- If `MCSP` is `NP`-hard and lies in `P/poly`, then `NP enc ⊆ PPolyOn enc` for every encoding
`enc` of instances. -/
theorem NP_subset_PPolyOn_of_MCSP_npHard_of_mem_PPolyOn
    (hHard : NPHard MCSP.encInstance MCSP) (hPPoly : MCSP ∈ PPolyOn MCSP.encInstance)
    {α : Type} (enc : α ↪ List Bool) :
    NP enc ⊆ PPolyOn enc :=
  fun A hA => (hHard enc A hA).mem_PPolyOn hPPoly

/-- If `MCSP` is `NP`-hard and lies in `P/poly`, then the polynomial hierarchy collapses to its
second level: `PH enc = SigmaP 2 enc` for every encoding `enc` of instances. -/
theorem PH_eq_SigmaP_two_of_MCSP_npHard_of_mem_PPolyOn
    (hHard : NPHard MCSP.encInstance MCSP) (hPPoly : MCSP ∈ PPolyOn MCSP.encInstance)
    {α : Type} (enc : α ↪ List Bool) :
    PH enc = SigmaP 2 enc :=
  PH_eq_SigmaP_two_of_NP_subset_PPoly
    fun encB => NP_subset_PPolyOn_of_MCSP_npHard_of_mem_PPolyOn hHard hPPoly encB

end Cslib.Complexity
