/-
Copyright (c) 2026 D-Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: D-Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.CorrelationRobust
public import CslibFrontier.Crypto.Computational.DualLPN
public import CslibFrontier.Crypto.Protocols.MPC.DPF
public import CslibFrontier.Crypto.Protocols.VOLE.Basic
public import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# A pseudorandom correlation generator for subfield VOLE and silent random OT

A *pseudorandom correlation generator* (PCG) for subfield VOLE over `𝔽₂ ⊆ (𝔽₂)^κ` stretches two
short correlated seeds into a long VOLE correlation `w = u · Δ + v` with `u ∈ (𝔽₂)^M` and
`Δ ∈ (𝔽₂)^κ`, by local computation only. This module formalizes the typed core of
[BoyleCouteauGilboaIshaiKohlScholl2019] (CRYPTO 2019, §5.1, Fig. 3; and the derived silent random
OT of §5.2, Fig. 4), built on the GGM-tree DPF of `CslibFrontier/Crypto/Protocols/MPC/DPF.lean`
(`treeDPF`) and the regular dual-LPN assumption of
`CslibFrontier/Crypto/Computational/DualLPN.lean` (`RegularCode.DualLPN`).

* **Seeds (`pcgGen`, `pcgGenWithDelta`):** Given a global key `Δ : BitString κ` and `t` blocks of
  size `2 ^ d`, each block draws a uniform offset `point : BitString d` and generates two
  `treeDPF` keys for `pointFn point Δ : BitString d → BitString κ`. The sender holds the offsets
  and party-`false` keys; the receiver holds `Δ` and the party-`true` keys.
* **Local expansion (`pcgExpand`):** The sender outputs `u m = ∑ j, H j (point j) m`
  (`pcgSenderBits`, embedded as constant `0`/`1` elements of `BitString κ`) and
  `v = H · Eval(senderKey)`; the receiver outputs `w = H · Eval(receiverKey)`. Exact
  `VOLECorrelation.Valid` holds by DPF correctness (`pcgExpand_valid_of_mem_support_withDelta`,
  `pcgExpand_valid_of_mem_support`).
* **Word-level PCG security:** See `CslibFrontier/Crypto/Protocols/VOLE/PCG/SubfieldVOLE.lean` for
  the word-level PPT `subfieldVOLEPCG` with uniform random `Δ` and Definition 12 `PCG.Secure` for
  both corrupted parties (`subfieldVOLEPCG_secure`).
* **Silent random OT (`silentROTSender`, `silentROTReceiver`):** From any subfield VOLE correlation,
  `silentROT_correct` shows the receiver recovers the pad selected by its choice bit, and
  `silentROT_idealVOLE_sender_indistinguishable` reduces sender privacy on ideal uniform subfield
  VOLE correlations to `CorrelationRobust hash`.

## Scope

The silent-OT security result here is an intermediate step (`#5293`, `#13167`), not the full cited
Theorem 26 of [BoyleCouteauGilboaIshaiKohlScholl2019]:

* `silentROT_idealVOLE_sender_indistinguishable` reduces from the ideal uniform subfield VOLE
  distribution to one-bit `CorrelationRobust hash` ([IshaiKilianNissimPetrank2003], Definition 1)
  rather than `λ`-bit `𝔽₂`-correlation robustness (Definition 25, Theorem 26), and does not compose
  the PCG indistinguishability step with the hash step.

## Main definitions

* `Cslib.Crypto.Protocols.VOLE.PCGBlock`, `Cslib.Crypto.Protocols.VOLE.PCGSeeds`: block and seed
  records.
* `Cslib.Crypto.Protocols.VOLE.pcgBlockGen`, `Cslib.Crypto.Protocols.VOLE.pcgGenWithDelta`,
  `Cslib.Crypto.Protocols.VOLE.pcgGen`, `Cslib.Crypto.Protocols.VOLE.pcgExpand`: seed generation
  and local VOLE expansion.
* `Cslib.Crypto.Protocols.VOLE.pcgCode`, `Cslib.Crypto.Protocols.VOLE.pcgReceiverKeyWord`,
  `Cslib.Crypto.Protocols.VOLE.pcgSenderSeedWord`: code and word-encoding bridges shared with
  `SubfieldVOLE.lean`.
* `Cslib.Crypto.Protocols.VOLE.silentROTSender`, `Cslib.Crypto.Protocols.VOLE.silentROTReceiver`,
  `Cslib.Crypto.Protocols.VOLE.silentROTUnchosen`,
  `Cslib.Crypto.Protocols.VOLE.silentROTOfIdealVOLEView`,
  `Cslib.Crypto.Protocols.VOLE.silentROTIdealView`: silent random OT and its ideal-VOLE
  sender-privacy views.

## Main results

* `Cslib.Crypto.Protocols.VOLE.pcgExpand_valid_of_mem_support_withDelta`,
  `Cslib.Crypto.Protocols.VOLE.pcgExpand_valid_of_mem_support`,
  `Cslib.Crypto.Protocols.VOLE.pcgExpand_subfield`: exact VOLE validity and subfield property.
* `Cslib.Crypto.Protocols.VOLE.eval_replicate_append_split`: splitting replicated independent
  concatenated draws into independent prefix and suffix lists.
* `Cslib.Crypto.Protocols.VOLE.silentROT_correct`,
  `Cslib.Crypto.Protocols.VOLE.silentROT_idealVOLE_sender_indistinguishable`: silent random OT
  correctness and ideal-VOLE sender privacy under correlation robustness.

## References

* [E. Boyle, G. Couteau, N. Gilboa, Y. Ishai, L. Kohl, P. Scholl, *Efficient Pseudorandom
  Correlation Generators: Silent OT Extension and More*][BoyleCouteauGilboaIshaiKohlScholl2019],
  CRYPTO 2019, pp. 489–518 (§5.1–5.2, Figs. 3–4, full version HAL `hal-03373123v1`).
* [Y. Ishai, J. Kilian, K. Nissim, E. Petrank, *Extending Oblivious Transfers
  Efficiently*][IshaiKilianNissimPetrank2003], CRYPTO 2003, §5 (Definition 1, p. 157).
-/

public section

namespace Cslib.Crypto.Protocols.VOLE

open Cslib.Crypto Cslib.Crypto.Protocols.MPC Probability Turing.MultiTapeTM

variable {κ d t M : ℕ}

/-- One block of the seeds of `pcgGen`: a uniform offset `point` in the block and the two keys of
the GGM-tree DPF (`treeDPF`, `Out = BitString κ`) for the point function with value `Δ` at it.
The sender holds `point` and `senderKey`, the receiver holds `receiverKey`. -/
structure PCGBlock (κ d : ℕ) where
  /-- The offset of the block's error coordinate. -/
  point : BitString d
  /-- The sender's DPF key (party `false`). -/
  senderKey : DPFTreeKey κ d (BitString κ)
  /-- The receiver's DPF key (party `true`). -/
  receiverKey : DPFTreeKey κ d (BitString κ)

/-- The seeds of both parties: the receiver's global key `delta` and `t` blocks. -/
structure PCGSeeds (κ d t : ℕ) where
  /-- The receiver's global key `Δ`. -/
  delta : BitString κ
  /-- The blocks, one for each block of the regular error. -/
  blocks : Fin t → PCGBlock κ d

/-- Sample one block for the payload `Δ`. -/
@[expose] noncomputable def pcgBlockGen
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (Δ : BitString κ) : ProbComp (PCGBlock κ d) := do
  let point ← ProbComp.uniform (BitString d)
  let keys ← (treeDPF prg id).gen point Δ
  return { point, senderKey := keys.1, receiverKey := keys.2 }

/-- Seed generation for a given global key `Δ`: `t` independent blocks. -/
@[expose] noncomputable def pcgGenWithDelta
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (t : ℕ) (Δ : BitString κ) : ProbComp (PCGSeeds κ d t) := do
  let blocks ← OracleComp.replicateFin t (pcgBlockGen prg Δ)
  return { delta := Δ, blocks }

/-- **Seed generation** ([BoyleCouteauGilboaIshaiKohlScholl2019], Fig. 3, `Gen`, with the
regular error): a uniform global key `Δ` and `t` independent blocks. -/
@[expose] noncomputable def pcgGen
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (t : ℕ) : ProbComp (PCGSeeds κ d t) := do
  let Δ ← ProbComp.uniform (BitString κ)
  pcgGenWithDelta prg t Δ

/-- The sender's bits `u = e · H`, for the code whose column of block `j` at offset `x` is
`H j x`: the XOR over the blocks of the columns at their offsets. -/
@[expose] def pcgSenderBits (H : Fin t → BitString d → Fin M → Bool) (s : PCGSeeds κ d t) :
    Fin M → Bool :=
  fun m => ∑ j, H j (s.blocks j).point m

/-- Compress a `BitString κ`-valued vector on the positions with the code `H`. -/
@[expose] def pcgCompress (H : Fin t → BitString d → Fin M → Bool)
    (f : Fin t → BitString d → BitString κ) : Fin M → BitString κ :=
  fun m => ∑ j, ∑ x, if H j x m then f j x else 0

/-- **Expansion** ([BoyleCouteauGilboaIshaiKohlScholl2019], Fig. 3, `Expand`). The sender
computes `u = e · H` and `v = H` applied to the full-domain evaluation of its keys; the receiver
computes `w = H` applied to the evaluation of its keys. Elements of `𝔽₂` are the constant words
of `BitString κ`, so the subfield VOLE correlation is a `VOLECorrelation (BitString κ) M` whose
`u` is constant in each coordinate. -/
@[expose] noncomputable def pcgExpand
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (H : Fin t → BitString d → Fin M → Bool) (s : PCGSeeds κ d t) :
    VOLECorrelation (BitString κ) M where
  u m := fun _ => pcgSenderBits H s m
  v := pcgCompress H fun j x => (treeDPF prg id).eval false (s.blocks j).senderKey x
  delta := s.delta
  w := pcgCompress H fun j x => (treeDPF prg id).eval true (s.blocks j).receiverKey x

/-- **Correctness for a given global key**: every expansion of seeds from `pcgGenWithDelta` is a
valid VOLE correlation, for every code `H`. -/
theorem pcgExpand_valid_of_mem_support_withDelta
    {prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool))}
    (H : Fin t → BitString d → Fin M → Bool) {Δ : BitString κ} {s : PCGSeeds κ d t}
    (hs : s ∈ (ProbComp.eval (pcgGenWithDelta prg t Δ)).support) :
    (pcgExpand prg H s).Valid := by
  supp_cases hs [pcgGenWithDelta] with ⟨blocks, hblocks, rfl⟩
  have hkeys (j : Fin t) : ((blocks j).senderKey, (blocks j).receiverKey) ∈
      (ProbComp.eval ((treeDPF prg id).gen (blocks j).point Δ)).support := by
    have hj := (ProbComp.mem_support_replicateFin_iff _ _ _).mp hblocks j
    supp_cases hj [pcgBlockGen] with ⟨point, keys, hk, hb⟩
    exact hb ▸ hk
  intro m
  rw [← add_right_inj ((pcgExpand prg H ⟨Δ, blocks⟩).v m), add_left_comm,
    BitString.add_self, add_zero]
  funext i
  simp only [pcgExpand, pcgCompress, pcgSenderBits, ← Finset.sum_add_distrib, Finset.sum_apply,
    Pi.add_apply, Pi.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hpt (x : BitString d) :
      (if H j x m then (treeDPF prg id).eval false (blocks j).senderKey x else 0) i +
        (if H j x m then (treeDPF prg id).eval true (blocks j).receiverKey x else 0) i =
        if x = (blocks j).point then H j x m * Δ i else 0 := by
    have hc := congrFun (treeDPF_correct prg id _ _ x _ _ (hkeys j)) i
    simp only [Pi.add_apply, pointFn] at hc
    cases H j x m <;>
      simp [hc, Bool.mul_eq_and, apply_ite (fun f : BitString κ => f i),
        show (0 : Bool) = false from rfl]
  simp [hpt]

/-- **Correctness**: every expansion of seeds from `pcgGen` is a valid VOLE correlation, for
every code `H`. -/
theorem pcgExpand_valid_of_mem_support
    {prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool))}
    (H : Fin t → BitString d → Fin M → Bool) {s : PCGSeeds κ d t}
    (hs : s ∈ (ProbComp.eval (pcgGen prg t)).support) :
    (pcgExpand prg H s).Valid := by
  supp_cases hs [pcgGen] with ⟨Δ, hwd⟩
  exact pcgExpand_valid_of_mem_support_withDelta H hwd

/-- Every entry of `u` in `pcgExpand` lies in `{0, 1} ⊆ BitString κ`. -/
theorem pcgExpand_subfield
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (H : Fin t → BitString d → Fin M → Bool) (s : PCGSeeds κ d t) (m : Fin M) :
    (pcgExpand prg H s).u m = 0 ∨ (pcgExpand prg H s).u m = 1 := by
  dsimp only [pcgExpand]
  cases pcgSenderBits H s m <;> [left; right] <;> rfl

/-! ### Words and the security steps -/

section Words

variable (C : RegularCode)

/-- The code `C` at parameter `n` as bits: the `m`-th bit of the column of block `j` at offset
`x`. -/
@[expose] def pcgCode (n : ℕ) :
    Fin (C.blocks n) → BitString (C.blockDepth n) → Fin (C.length n) → Bool :=
  fun j x m => (C.column n j (List.ofFn x)).getD m false

/-- The receiver's DPF key words, concatenated. -/
@[expose] def pcgReceiverKeyWord (s : PCGSeeds κ d t) : List Bool :=
  (List.ofFn fun j => encodeDPFTreeKey (s.blocks j).receiverKey).flatten

/-- The sender's seed as a word: its DPF key words, each followed by its offset. -/
@[expose] def pcgSenderSeedWord (s : PCGSeeds κ d t) : List Bool :=
  (List.ofFn fun j =>
    encodeDPFTreeKey (s.blocks j).senderKey ++ List.ofFn (s.blocks j).point).flatten

/-- Splitting `t` independent draws of `k ++ r` (where every supported `k` has fixed length `L`)
into the list of `L`-bit prefixes and the list of suffixes yields independent replicated lists. -/
theorem eval_replicate_append_split (S₁ S₂ : ProbComp (List Bool)) (L : ℕ)
    (hL : ∀ k ∈ (ProbComp.eval S₂).support, k.length = L) :
    ∀ t : ℕ,
      (ProbComp.eval (OracleComp.replicate t (do
        let r ← S₁
        let k ← S₂
        return k ++ r))).map (fun bs => (bs.map (·.take L), bs.map (·.drop L))) =
      (ProbComp.eval (OracleComp.replicate t S₂)).bind fun ks =>
        (ProbComp.eval (OracleComp.replicate t S₁)).map fun rs => (ks, rs)
  | 0 => by simp
  | t + 1 => by
    have ih := eval_replicate_append_split S₁ S₂ L hL t
    simp only [OracleComp.replicate_succ, pmf_norm, List.map_cons]
    pmf_hoist (ProbComp.eval S₂)
    refine Probability.PMF.bind_congr_on_support _ _ _ fun k hk => ?_
    simp only [List.take_left' (hL k hk), List.drop_left' (hL k hk)]
    trans (ProbComp.eval S₁).bind fun r =>
      ((ProbComp.eval (OracleComp.replicate t (do let r ← S₁; let k ← S₂; return k ++ r))).map
        fun bs => (bs.map (·.take L), bs.map (·.drop L))).map fun p => (k :: p.1, r :: p.2)
    · simp only [← PMF.bind_pure_comp, pmf_norm]
    · rw [ih]
      pmf_swap

end Words

/-! ### Silent random OT from subfield VOLE -/

section SilentROT

/-- The silent ROT sender, holding the VOLE receiver's `(Δ, w)`, outputs the pads
`(Hcr m (w m), Hcr m (w m + Δ))` ([BoyleCouteauGilboaIshaiKohlScholl2019], Fig. 4). -/
@[expose] def silentROTSender {L : Type} (Hcr : Fin M → BitString κ → L)
    (c : VOLECorrelation (BitString κ) M) : Fin M → L × L :=
  fun m => (Hcr m (c.w m), Hcr m (c.w m + c.delta))

/-- The silent ROT receiver, holding the VOLE sender's `(u, v)`, outputs `Hcr m (v m)`, the pad
selected by its choice bit `u m` ([BoyleCouteauGilboaIshaiKohlScholl2019], Fig. 4). -/
@[expose] def silentROTReceiver {L : Type} (Hcr : Fin M → BitString κ → L)
    (c : VOLECorrelation (BitString κ) M) : Fin M → L :=
  fun m => Hcr m (c.v m)

/-- The pad the receiver did not choose. -/
@[expose] def silentROTUnchosen {L : Type} (Hcr : Fin M → BitString κ → L)
    (c : VOLECorrelation (BitString κ) M) : Fin M → L :=
  fun m => if c.u m = 1 then (silentROTSender Hcr c m).1 else (silentROTSender Hcr c m).2

/-- **Silent ROT correctness** ([BoyleCouteauGilboaIshaiKohlScholl2019], Fig. 4): for every valid
VOLE correlation whose `u` coordinates lie in `{0, 1} ⊆ BitString κ` (such as `pcgExpand`), the
receiver obtains the pad indexed by its choice bit. -/
theorem silentROT_correct {L : Type} (Hcr : Fin M → BitString κ → L)
    {c : VOLECorrelation (BitString κ) M} (hc : c.Valid)
    (hsub : ∀ m, c.u m = 0 ∨ c.u m = 1) (m : Fin M) :
    silentROTReceiver Hcr c m =
      if c.u m = 1 then (silentROTSender Hcr c m).2 else (silentROTSender Hcr c m).1 := by
  simp only [silentROTReceiver, silentROTSender, hc m]
  by_cases h1 : c.u m = 1
  · simp [h1, add_comm c.delta, add_assoc]
  · rw [ite_eq_right fun h => absurd h h1, (hsub m).resolve_right h1, zero_mul, zero_add]

/-- The unchosen pad equals `Hcr m (c.v m + c.delta)` whenever the VOLE correlation is valid and
its `u` coordinates lie in `{0, 1}`. -/
theorem silentROTUnchosen_eq {L : Type} (Hcr : Fin M → BitString κ → L)
    {c : VOLECorrelation (BitString κ) M} (hc : c.Valid)
    (hsub : ∀ m, c.u m = 0 ∨ c.u m = 1) (m : Fin M) :
    silentROTUnchosen Hcr c m = Hcr m (c.v m + c.delta) := by
  simp only [silentROTUnchosen, silentROTSender, hc m]
  by_cases h1 : c.u m = 1
  · simp [h1, add_comm]
  · rw [ite_eq_right fun h => absurd h h1, (hsub m).resolve_right h1, zero_mul, zero_add]

/-- The receiver's view in silent ROT when the subfield VOLE correlation is sampled from the ideal
uniform distribution rather than `pcgGen`/`pcgExpand`: `(u, v)` together with the unchosen pads
`Hcr m (v m + Δ)`. -/
@[expose] noncomputable def silentROTOfIdealVOLEView (hash : List Bool → Bool) (m : ℕ → ℕ)
    (n : ℕ) : PMF (List Bool) :=
  (PMF.uniformOfFintype (BitString (m n))).bind fun u =>
    (PMF.uniformOfFintype (Fin (m n) → BitString n)).bind fun v =>
      (PMF.uniformOfFintype (BitString n)).map fun delta =>
        List.ofFn u ++ CorrelationRobust.inputsWord n (m n) v ++
          List.ofFn (silentROTUnchosen (CorrelationRobust.atLevel hash n (m n))
            (voleSample (fun j _ => u j) v delta))

/-- The ideal counterpart: the receiver's view `(u, v)` with independent uniform bits in place of
the unchosen pads. -/
@[expose] noncomputable def silentROTIdealView (m : ℕ → ℕ) (n : ℕ) : PMF (List Bool) :=
  (PMF.uniformOfFintype (BitString (m n))).bind fun u =>
    (PMF.uniformOfFintype (Fin (m n) → BitString n)).bind fun v =>
      (BitString.uniformList (m n)).map fun r =>
        List.ofFn u ++ CorrelationRobust.inputsWord n (m n) v ++ r

private noncomputable def silentROTCRReduction (m : ℕ → ℕ) (D : Distinguisher) :
    CorrelationRobust.Distinguisher m :=
  fun k p => do
    let u ← BitString.sampleList (m k)
    D k (u ++ CorrelationRobust.inputsWord k (m k) p.1 ++ List.ofFn p.2)

private theorem isPPT_silentROTCRReduction {m : ℕ → ℕ} {D : Distinguisher}
    (hD : IsPPT encBool D) :
    CorrelationRobust.Distinguisher.IsPPT (silentROTCRReduction m D) := by
  have _ := CorrelationRobust.encInput_level_polyTime m .id'
  have _ := (CorrelationRobust.encInput_inputs_polyTime m .id').of_enc_eq
    (g := fun x : CorrelationRobust.Input m =>
      CorrelationRobust.inputsWord x.level (m x.level) x.inputs) (encD := encBits) fun _ => rfl
  have hout := (CorrelationRobust.encInput_outputs_polyTime m .id').of_enc_eq
    (g := fun x : CorrelationRobust.Input m => List.ofFn x.outputs) (encD := encBits) fun _ => rfl
  have _ : ComputableInPolyTime (fun x : CorrelationRobust.Input m => m x.level)
      (CorrelationRobust.encInput m) encUnary := by
    rw [show (fun x : CorrelationRobust.Input m => m x.level) =
      fun x => (List.ofFn x.outputs).length from funext fun x => by simp]
    realize_ppt
  have _ := hD.on
  realize_ppt [CorrelationRobust.Distinguisher.IsPPT, silentROTCRReduction]

/-- Ideal-VOLE step toward [BoyleCouteauGilboaIshaiKohlScholl2019], Theorem 26 (not the cited
result; `#5293`, `#13167`). On an ideal uniform subfield VOLE correlation of polynomially bounded
batch size `m n`, if `hash` is correlation robust then the receiver's view `(u, v)` together with
the unchosen pads is computationally indistinguishable from `(u, v)` with uniform bits.

Open gaps relative to Theorem 26 (`#5293`, `#13167`): correlations are drawn from the ideal uniform
subfield VOLE distribution rather than `pcgGen`/`pcgExpand`, and one-bit `CorrelationRobust hash`
([IshaiKilianNissimPetrank2003], Definition 1) is used instead of `λ`-bit `𝔽₂`-correlation
robustness (Definition 25). -/
theorem silentROT_idealVOLE_sender_indistinguishable {hash : List Bool → Bool}
    (hCR : CorrelationRobust hash) {m : ℕ → ℕ} (hm : PolynomiallyBounded m) :
    ComputationallyIndistinguishable (silentROTOfIdealVOLEView hash m) (silentROTIdealView m) := by
  intro D hD
  have hreal (k : ℕ) : distinguishingGame (silentROTOfIdealVOLEView hash m k) (D k) =
      CorrelationRobust.realGame (CorrelationRobust.atLevel hash k (m k))
        (silentROTCRReduction m D k) := by
    have hun (u : BitString (m k)) (v : Fin (m k) → BitString k) (delta : BitString k) :
        silentROTUnchosen (CorrelationRobust.atLevel hash k (m k))
          (voleSample (fun j _ => u j) v delta) =
          fun j => CorrelationRobust.atLevel hash k (m k) j (v j + delta) := funext fun j =>
      silentROTUnchosen_eq _ (valid_voleSample _ _ _)
        (fun i => (Bool.eq_false_or_eq_true (u i)).symm.imp (fun h => funext fun _ => h)
          (fun h => funext fun _ => h)) j
    simp only [silentROTOfIdealVOLEView, distinguishingGame_eq_bind, CorrelationRobust.realGame,
      silentROTCRReduction, ProbComp.eval_uniform, BitString.eval_sampleList, BitString.uniformList,
      pmf_norm, hun]
    pmf_swap
  have hideal (k : ℕ) : distinguishingGame (silentROTIdealView m k) (D k) =
      CorrelationRobust.idealGame (silentROTCRReduction m D k) := by
    simp only [silentROTIdealView, distinguishingGame_eq_bind, CorrelationRobust.idealGame,
      silentROTCRReduction, ProbComp.eval_uniform, BitString.eval_sampleList, BitString.uniformList,
      pmf_norm]
    pmf_swap
  simpa only [hreal, hideal] using
    hCR.secure m hm (silentROTCRReduction m D) (isPPT_silentROTCRReduction hD)

end SilentROT

end Cslib.Crypto.Protocols.VOLE
