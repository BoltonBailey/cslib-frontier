/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.MLDSA.RandomXofMatrix
public import CslibFrontier.Crypto.Computational.MLDSA.SigningSimulation
import CslibFrontier.Probability.IID.FirstSome
import CslibFrontier.Probability.PMF.UniformExtend
import CslibFrontier.Probability.PMF.Support
import Batteries.Data.Vector.Lemmas

/-!
# Algorithm 34 masks in the shared random-XOF signing game

[FIPS 204][NISTFIPS204], Algorithms 7 and 34, read one SHAKE256 stream per 64-byte masking
seed and two-byte nonce. BitUnpack sends its initial bytes bijectively to the signed
coefficient box. The table is indexed by the literal 528-bit input and sampled before any
key generation or quantum interaction. Its other uses, including Algorithm 33 at a coincident
address and longer adversarial queries, see the same bytes. When those expansion bytes are
private, the full capped signing loop has the same signature-or-failure law as drawing a fresh
mask from `signingMaskLaw` on every attempt. Both executions hash each commitment with the
ambient XOF and stop on sparse-challenge exhaustion.
-/

public section

namespace Cslib.Crypto.MLDSA.FIPS204

open Cslib.Probability

/-- One signed integer from Algorithm 34's half-open interval `(-γ₁, γ₁]`. -/
abbrev MaskCoefficient (s : Level) := ↥(Finset.Ioc (-(s.params.γ₁ : ℤ)) (s.params.γ₁ : ℤ))

/-- At a 528-bit masking seed and nonce address, store all 256 signed coefficients. -/
abbrev MaskTable (s : Level) := BitString 528 → Fin 256 → MaskCoefficient s

instance (s : Level) : Nonempty (MaskCoefficient s) :=
  ⟨⟨0, Finset.mem_Ioc.mpr (by
    have h : 0 < s.params.γ₁ := by cases s <;> decide
    exact ⟨by omega, by omega⟩)⟩⟩

private abbrev width (s : Level) := s.params.γ₁.log2 + 1

private theorem range_width (s : Level) : 2 ^ width s = 2 * s.params.γ₁ := by cases s <;> decide

private def ringRow {s : Level} (r : Fin 256 → MaskCoefficient s) : Poly :=
  fun j => ((r j).val : ZMod 8380417)

private theorem centered {s : Level} (r : Fin 256 → MaskCoefficient s) (j : Fin 256) :
    ((ringRow r) j).valMinAbs = (r j).val := by
  refine (ZMod.valMinAbs_spec _ _).mpr ⟨rfl, ?_⟩
  have bounds := Finset.mem_Ioc.mp (r j).property
  have limit : 2 * s.params.γ₁ < 8380417 := by cases s <;> decide
  constructor <;> norm_num <;> omega

private def packRow (s : Level) (r : Fin 256 → MaskCoefficient s) :
    FixedBytes (maskPolyBytes s) :=
  fun i => (packSigned (width s) s.params.γ₁ (fun _ : Fin 1 => ringRow r))[i.val]'(by
    simpa only [length_packSigned, Nat.mul_one] using i.isLt)

private theorem packRow_list (s : Level) (r : Fin 256 → MaskCoefficient s) :
    (packRow s r).toList = packSigned (width s) s.params.γ₁ (fun _ : Fin 1 => ringRow r) := by
  refine List.ext_getElem (by simp only [FixedBytes.length_toList, length_packSigned, Nat.mul_one,
    maskPolyBytes, width]) fun _ _ _ => ?_
  simp only [FixedBytes.toList, List.getElem_ofFn, packRow]

private def decodeRow (s : Level) (bytes : List Byte) : Poly :=
  (decodeMaskRow s bytes).get

private theorem unpack_row (s : Level) (r : Fin 256 → MaskCoefficient s) (j : Fin 256) :
    decodeRow s (packRow s r).toList j = (ringRow r) j := by
  rw [decodeRow, packRow_list]
  apply (List.append_nil _ ▸ unpackSigned_packSigned (width := width s) (upper := s.params.γ₁)
    (fun _ : Fin 1 => ringRow r) [] ?_ 0 j)
  intro _ j
  rw [centered, range_width]
  have := Finset.mem_Ioc.mp (r j).property
  omega

private noncomputable def packedEquiv (s : Level) :
    (Fin 256 → MaskCoefficient s) ≃ FixedBytes (maskPolyBytes s) :=
  Equiv.ofBijective (packRow s) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨
    fun u v h => funext fun j => Subtype.ext (by
      rw [← centered u j, ← centered v j, ← unpack_row s u j, ← unpack_row s v j, h]), by
    have size : Fintype.card (MaskCoefficient s) = 2 ^ width s := by
      rw [range_width]
      simp only [MaskCoefficient, Fintype.card_coe, Int.card_Ioc]
      omega
    simp only [FixedBytes, Fintype.card_fun, size, Fintype.card_fin, Byte, maskPolyBytes, width,
      ← pow_mul]
    exact congrArg (2 ^ ·) (by cases s <;> decide)⟩)

/-- The raw SHAKE256 word for one Algorithm 34 polynomial, including the two-byte nonce.
Algorithm 33 accesses precisely the same stream if supplied the same word. -/
def maskAddress (seed : FixedBytes 64) (nonce : ℕ) : BitString 528 :=
  BitString.ofList 528 (Keccak.bytesToBitsLE (nonceInput seed.toList nonce))

private theorem packedEquiv_apply (s : Level) (r : Fin 256 → MaskCoefficient s) :
    packedEquiv s r = packRow s r := Equiv.ofBijective_apply _ _ r
private theorem maskAddress_bits (seed : FixedBytes 64) (nonce : ℕ) :
    List.ofFn (maskAddress seed nonce) = Keccak.bytesToBitsLE (nonceInput seed.toList nonce) :=
  BitString.ofFn_ofList (length_nonceInput_bits seed nonce)

private abbrev MaskByte (s : Level) := BitString 528 × Fin (maskPolyBytes s)

private noncomputable def packedTable (s : Level) : MaskTable s ≃ (MaskByte s → Byte) where
  toFun t p := packRow s (t p.1) p.2
  invFun t x := (packedEquiv s).symm (fun i => t (x, i))
  left_inv t := funext fun x => (packedEquiv s).symm_apply_apply (t x)
  right_inv t := funext fun p => congrFun ((packedEquiv s).apply_symm_apply
    (fun i => t (p.1, i))) p.2

private def maskPoint {s : Level} {a b : ℕ} (ha : 528 ≤ a) (hb : maskPolyBytes s ≤ b)
    (p : MaskByte s) : Xofs.RawWord a × Fin b :=
  (Xofs.rawWord (List.ofFn p.1) (by rwa [List.length_ofFn]), Fin.castLE hb p.2)

private theorem maskPoint_injective {s : Level} {a b : ℕ} (ha : 528 ≤ a)
    (hb : maskPolyBytes s ≤ b) : Function.Injective (maskPoint ha hb) := by
  intro p q h
  have raw := congrArg (fun v : Xofs.RawWord a × Fin b => List.ofFn v.1.bits) h
  simp only [maskPoint, Xofs.rawWord, BitString.ofFn_ofList rfl] at raw
  exact Prod.ext (List.ofFn_inj.mp raw) (Fin.ext (congrArg (fun v => v.2.val) h))

/-- Sample the finite raw XOF pair with its Algorithm 34 prefixes set to the packed signed
polynomials in `masks`. Every other sampled byte, including each longer stream suffix,
is independent and uniform. The background supplies bytes beyond the finite table. -/
noncomputable def Xofs.sampleWithMasks (base : Xofs) {s : Level} {a b : ℕ}
    (ha : 528 ≤ a) (hb : maskPolyBytes s ≤ b) (masks : MaskTable s) : PMF Xofs := do
  let t₂ ← PMF.uniformOfFintype (Xofs.PrefixTable a b)
  let t₁ ← PMF.uniformOfFintype (Xofs.PrefixTable a b)
  return ⟨Xofs.installPrefixTable base.h128 t₁, Xofs.installPrefixTable base.h256
    (Function.extend (maskPoint ha hb) (packedTable s masks) t₂)⟩

/-- Installing independent uniform signed mask coefficients before key generation preserves
the distribution of the entire finite pair of raw SHAKE oracles. Any subsequent signing and
coherent quantum access, including repeated or overlapping reads, uses that same pair. -/
theorem Xofs.uniform_sampleWithMasks (base : Xofs) (s : Level) {a b : ℕ}
    (ha : 528 ≤ a) (hb : maskPolyBytes s ≤ b) :
    (PMF.uniformOfFintype (MaskTable s)).bind (base.sampleWithMasks ha hb) =
      base.uniformPrefixes a b := by
  rw [Xofs.uniformPrefixes_eq_independentTables, ← PMF.uniformOfFintype_bind_bind_extend
    (κ := Byte) (maskPoint ha hb) fun t₂ => (PMF.uniformOfFintype (Xofs.PrefixTable a b)).map
      fun t₁ => Xofs.mk (Xofs.installPrefixTable base.h128 t₁)
        (Xofs.installPrefixTable base.h256 t₂),
    ← PMF.uniformOfFintype_map_equiv (packedTable s), PMF.bind_comm, PMF.bind_map]
  unfold Xofs.sampleWithMasks
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map, Function.comp_def]

private theorem read_mask_row {s : Level} {a b : ℕ} (ha : 528 ≤ a)
    (hb : maskPolyBytes s ≤ b) (base : ExtendableOutput) (t : Xofs.PrefixTable a b)
    (masks : MaskTable s) (seed : FixedBytes 64) (nonce : ℕ) :
    (Xofs.installPrefixTable base
      (Function.extend (maskPoint ha hb) (packedTable s masks) t)).readBytes
      (nonceInput seed.toList nonce) (maskPolyBytes s) =
        (packRow s (masks (maskAddress seed nonce))).toList := by
  rw [ExtendableOutput.readBytes]
  set x := Keccak.bytesToBitsLE (nonceInput seed.toList nonce)
  set G := Xofs.installPrefixTable base (Function.extend (maskPoint ha hb) (packedTable s masks) t)
  refine List.ext_getElem ((G.length_read x _).trans (FixedBytes.length_toList _).symm)
    fun i hi _ => ?_
  have hit : i < maskPolyBytes s := hi.trans_le (G.length_read ..).le
  have hx : x.length ≤ a := (length_nonceInput_bits seed nonce).le.trans ha
  have loc : maskPoint ha hb (maskAddress seed nonce, ⟨i, hit⟩) =
      (Xofs.rawWord x hx, ⟨i, hit.trans_le hb⟩) := by
    simp only [maskPoint, maskAddress_bits]
    rfl
  rw [ExtendableOutput.getElem_read G x hit]
  simp only [G, Xofs.byteAt_installPrefixTable, dite_eq_left (And.intro hx (hit.trans_le hb)),
    ← loc, (maskPoint_injective ha hb).extend_apply, FixedBytes.toList, List.getElem_ofFn]
  rfl

/-- The raw SHAKE256 read at the seed and nonce returns the FIPS packing of the supplied
coefficients. This is also the stream available to Algorithm 33 and coherent prefix queries. -/
theorem Xofs.read_mask_of_mem_sampleWithMasks {base H : Xofs} {s : Level} {a b : ℕ}
    {ha : 528 ≤ a} {hb : maskPolyBytes s ≤ b} {masks : MaskTable s}
    (h : H ∈ (base.sampleWithMasks ha hb masks).support) (seed : FixedBytes 64) (nonce : ℕ) :
    H.h256.readBytes (nonceInput seed.toList nonce) (maskPolyBytes s) =
      packSigned (s.params.γ₁.log2 + 1) s.params.γ₁ (fun _ : Fin 1 => fun j =>
        ((masks (maskAddress seed nonce) j).val : ZMod 8380417)) := by
  simp only [Xofs.sampleWithMasks, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h
  obtain ⟨t₂, -, t₁, -, rfl⟩ := h
  exact (read_mask_row ha hb base.h256 t₂ masks seed nonce).trans (packRow_list ..)

/-- At every oracle in the sampled pair, the actual Algorithm 34 decoder returns the
specified signed coefficients at the actual raw input. This is simultaneous over all masking
seeds and counters, including seeds chosen from that same oracle and all 814 signing attempts. -/
theorem Xofs.expandMask_of_mem_sampleWithMasks {base H : Xofs} {s : Level} {a b : ℕ}
    {ha : 528 ≤ a} {hb : maskPolyBytes s ≤ b} {masks : MaskTable s}
    (h : H ∈ (base.sampleWithMasks ha hb masks).support) (seed : FixedBytes 64) (κ : ℕ)
    (i : Fin s.params.ℓ) (j : Fin 256) :
    (((H.expandMask s seed.toList κ).get i).get j) =
      ((masks (maskAddress seed (κ + i.val)) j).val : ZMod 8380417) := by
  simp only [Xofs.expandMask, expandMaskFrom, Vector.get_ofFn]
  rw [Xofs.read_mask_of_mem_sampleWithMasks h seed (κ + i.val)]
  exact packRow_list s (masks (maskAddress seed (κ + i.val))) ▸
    unpack_row s (masks (maskAddress seed (κ + i.val))) j

private abbrev ScheduledRow (s : Level) := Fin 814 × Fin s.params.ℓ

private def schedule (s : Level) (p : ScheduledRow s) : ℕ :=
  signingAttemptCounter s.params 0 p.1 + p.2.val

private theorem nonce_lt (s : Level) (p : ScheduledRow s) : schedule s p < 65536 := by
  have h := p.1.isLt
  have hi := p.2.isLt
  cases s <;> dsimp only [schedule, signingAttemptCounter, Level.params, Params.mldsa44,
    Params.mldsa65, Params.mldsa87] at * <;> omega

private theorem schedule_injective (s : Level) (seed : FixedBytes 64) :
    Function.Injective (fun p : ScheduledRow s => maskAddress seed (schedule s p)) := by
  intro p q h
  have raw := congrArg List.ofFn h
  simp only [maskAddress_bits] at raw
  have hℓ : 0 < s.params.ℓ := by cases s <;> decide
  have heq : p.1.val * s.params.ℓ + p.2.val = q.1.val * s.params.ℓ + q.2.val := by
    simpa only [schedule, signingAttemptCounter, Nat.zero_add] using
      eq_of_nonceInput_eq (nonce_lt s p) (nonce_lt s q) (Keccak.bytesToBitsLE_injective raw)
  have h1 : p.1.val = q.1.val := by
    have hdiv := congrArg (· / s.params.ℓ) heq
    rwa [Nat.mul_comm p.1.val, Nat.mul_comm q.1.val, Nat.mul_add_div hℓ, Nat.mul_add_div hℓ,
      Nat.div_eq_of_lt p.2.isLt, Nat.div_eq_of_lt q.2.isLt, Nat.add_zero, Nat.add_zero] at hdiv
  exact Prod.ext (Fin.ext h1) (Fin.ext (Nat.add_left_cancel (h1 ▸ heq)))

/-- At a fixed masking seed, the 814 scheduled Algorithm 7 attempts occupy distinct
Algorithm 34 addresses. Their entire array of signed coefficient rows is uniform together,
including the last polynomial of the last attempt. -/
private theorem uniform_scheduledMasks (s : Level) (seed : FixedBytes 64) :
    (PMF.uniformOfFintype (MaskTable s)).map (fun masks (p : Fin 814 × Fin s.params.ℓ) =>
      masks (maskAddress seed (schedule s p))) =
    PMF.uniformOfFintype (Fin 814 × Fin s.params.ℓ → Fin 256 → MaskCoefficient s) :=
  PMF.uniformOfFintype_pi_map_comp_embedding
    (α := Fin 256 → MaskCoefficient s) ⟨_, schedule_injective s seed⟩

/-- In the original joint random-XOF experiment, Algorithm 34 at a fixed seed produces an
independent uniform signed coefficient at every position in the full 814-attempt schedule.
The output coefficients are embedded in the FIPS ring. -/
private theorem Xofs.uniformPrefixes_expandMask_coefficients (base : Xofs) (s : Level) {a b : ℕ}
    (ha : 528 ≤ a) (hb : maskPolyBytes s ≤ b) (seed : FixedBytes 64) :
    (base.uniformPrefixes a b).map (fun H (p : Fin 814 × Fin s.params.ℓ) (j : Fin 256) =>
      (((H.expandMask s seed.toList (signingAttemptCounter s.params 0 p.1)).get p.2).get j)) =
      (PMF.uniformOfFintype (Fin 814 × Fin s.params.ℓ → Fin 256 → MaskCoefficient s)).map
        fun rows p j => ((rows p j).val : ZMod 8380417) := by
  rw [← base.uniform_sampleWithMasks s ha hb, PMF.map_bind, ← uniform_scheduledMasks s seed,
    PMF.map_comp]
  refine congrArg (PMF.bind _) (funext fun masks =>
    PMF.bind_eq_pure_of_forall_mem_support fun _ hH => congrArg PMF.pure <|
      funext fun p => funext fun j => Xofs.expandMask_of_mem_sampleWithMasks hH seed _ p.2 j)

private abbrev Coefficients (s : Level) := Fin s.params.ℓ → Fin 256 → MaskCoefficient s

private theorem maskLaw_coefficients (s : Level) :
    (PMF.uniformOfFintype (Coefficients s)).map (fun r i => ringRow (r i)) =
      signingMaskLaw s.params (by cases s <;> decide) :=
  (signingMaskLaw_eq_map_Ioc s.params (by cases s <;> decide) (by cases s <;> decide)).symm

private theorem iid_coefficients (s : Level) (k : ℕ) :
    (PMF.uniformOfFintype (Fin k × Fin s.params.ℓ → Fin 256 → MaskCoefficient s)).map
        (fun r i j => ringRow (r (i, j))) =
      PMF.iid (signingMaskLaw s.params (by cases s <;> decide)) k := by
  rw [← maskLaw_coefficients, PMF.iid_map, PMF.iid_uniformOfFintype,
    ← PMF.uniformOfFintype_map_equiv
      (Equiv.curry (Fin k) (Fin s.params.ℓ) (Fin 256 → MaskCoefficient s)), PMF.map_comp]
  rfl

/-- All 814 scheduled Algorithm 34 masks have the joint IID law used by the signing simulator. -/
theorem Xofs.uniformPrefixes_expandMask_schedule (base : Xofs) (s : Level) {a b : ℕ}
    (ha : 528 ≤ a) (hb : maskPolyBytes s ≤ b) (seed : FixedBytes 64) :
    (base.uniformPrefixes a b).map (fun H (t : Fin 814) =>
      ringVectorCoeffs (H.expandMask s seed.toList (signingAttemptCounter s.params 0 t))) =
      PMF.iid (signingMaskLaw s.params (by cases s <;> decide)) 814 := by
  have law := congrArg (PMF.map Function.curry)
    (base.uniformPrefixes_expandMask_coefficients s ha hb seed)
  rw [PMF.map_comp, PMF.map_comp] at law
  rw [← iid_coefficients]
  exact law

private theorem maskFromRow_eq (s : Level) (row : FixedBytes 2 → FixedBytes (maskPolyBytes s))
    (κ : ℕ) (k : Fin s.params.ℓ) :
    ringVectorCoeffs (maskFromRow s row κ) k =
      decodeRow s (row (nonceSuffix (κ + k.val))).toList := by
  funext j
  rw [maskFromRow, expandMaskFrom, ringVectorCoeffs, decodeRow, Vector.get_ofFn]

/-- Reading the 814 scheduled mask polynomials from a uniform two-byte-indexed XOF row table
produces i.i.d. uniform masks in the signing mask distribution. -/
theorem iid_maskFromRow (s : Level) :
    (PMF.uniformOfFintype (FixedBytes 2 → FixedBytes (maskPolyBytes s))).map
        (fun row (i : Fin 814) =>
          ringVectorCoeffs (maskFromRow s row (signingAttemptCounter s.params 0 i))) =
      PMF.iid (signingMaskLaw s.params (by cases s <;> decide)) 814 := by
  let tag : ScheduledRow s ↪ FixedBytes 2 := ⟨fun p => nonceSuffix (schedule s p), fun _ _ h =>
    schedule_injective s 0 (by simp only [maskAddress, nonceInput, h])⟩
  let read (r : ScheduledRow s → FixedBytes (maskPolyBytes s)) (i : Fin 814) (k : Fin s.params.ℓ) :=
    decodeRow s (r (i, k)).toList
  have h1 : (fun (row : FixedBytes 2 → FixedBytes (maskPolyBytes s)) (i : Fin 814) =>
      ringVectorCoeffs (maskFromRow s row (signingAttemptCounter s.params 0 i))) =
      fun row => read (fun p => row (tag p)) := funext fun r => funext fun i => funext fun k =>
    maskFromRow_eq s r (signingAttemptCounter s.params 0 i) k
  let enc := Equiv.piCongrRight (fun _ : ScheduledRow s => packedEquiv s)
  have h2 : (fun r => read (enc r)) = fun (r : ScheduledRow s → Fin 256 → MaskCoefficient s)
      (i : Fin 814) (k : Fin s.params.ℓ) => ringRow (r (i, k)) :=
    funext fun r => funext fun i => funext fun k => funext fun j => by
      simpa only [read, enc, Equiv.piCongrRight_apply, Pi.map_apply, packedEquiv_apply] using
        unpack_row s (r (i, k)) j
  have law := congrArg (PMF.map read)
    ((PMF.uniformOfFintype_pi_map_comp_embedding (α := FixedBytes (maskPolyBytes s)) tag).trans
      (PMF.uniformOfFintype_map_equiv enc).symm)
  rw [PMF.map_comp, PMF.map_comp] at law
  exact (congrArg (PMF.map · _) h1).trans (law.trans
    ((congrArg (PMF.map · _) h2).trans (iid_coefficients s 814)))

private theorem cappedReplay {X Y : Type} (p : PMF X) (μ : PMF Y) (mask : X → ℕ → Y)
    (finish : Y → Option (Option (List Byte))) (stride k : ℕ)
    (law : p.map (fun x (i : Fin k) => mask x (0 + i.val * stride)) = PMF.iid μ k) :
    p.map (fun x => firstAccepted stride (fun nonce => finish (mask x nonce)) k 0) =
      ((List.range k).findSomeM? fun _ => μ.map (terminalReply ∘ finish)).map Option.join := by
  have online (xs : List ℕ) (len : xs.length = k) :
      (PMF.iid μ k).map (fun u => Fin.findSome? fun i => terminalReply (finish (u i))) =
        xs.findSomeM? fun _ => μ.map (terminalReply ∘ finish) := by
    subst k
    exact PMF.iid_map_findSome μ (terminalReply ∘ finish) xs
  rw [← online _ (List.length_range (n := k)), ← law, PMF.map_comp, PMF.map_comp]
  exact congrArg (PMF.map · p) (funext fun _ => firstAccepted_eq_terminal stride _ k 0)

/-- Drawing independent full-width bytes per nonce and drawing a fresh mask from the signing
simulator's coefficient box give the same native 814-attempt signing result. The ambient
commitment and challenge XOF is fixed throughout. Sparse expansion failure stops signing,
whereas a rejected response advances to the next mask. -/
theorem Xofs.privateMaskRetries_eq_iid (H : Xofs) (s : Level) (sk : PrivateKey s)
    (A : PublicMatrix s) (μ : List Bool) :
    let finish := fun (y : Fin s.params.ℓ → Poly) =>
      let w := moduleSISMap A y
      let d := H.commitmentDigest s (highBitsVec s.params w) μ
      finishSigningAttempt s sk y w d (H.sampleInBall s d)
    (PMF.uniformOfFintype (FixedBytes 2 → FixedBytes (maskPolyBytes s))).map (fun row =>
      H.signingRetries s sk A μ (maskFromRow s row)) =
      ((List.range 814).findSomeM? fun _ =>
        (signingMaskLaw s.params (by cases s <;> decide)).map fun y =>
          (finish y).elim (some none) (Option.map some)).map Option.join := by
  intro finish
  have native : H.attemptWithMask s sk A μ = finish := funext fun y => by
    simp only [Xofs.attemptWithMask, AttemptCommitment.ofMask, tabulateRingVector_eq, finish]
  have stop : (fun y => (finish y).elim (some none) (Option.map some)) = terminalReply ∘ finish :=
    funext fun y => by
      dsimp only [Function.comp_apply]
      cases finish y <;> rfl
  simpa only [Xofs.signingRetries, native, stop] using
    cappedReplay _ (signingMaskLaw s.params (by cases s <;> decide))
      (fun row nonce => ringVectorCoeffs (maskFromRow s row nonce)) finish s.params.ℓ 814
      (iid_maskFromRow s)

namespace QuantumSigningForger

/-- The quantum signing trial with the independent uniform lattice matrix and a pre-sampled
table of signed masking coefficients has the joint law of the matrix-prefix hybrid
averaged over the finite random XOFs. The equality retains both raw oracles, the public key,
final forgery, whole signing
log and setup failures, so it applies in particular to the fresh-digest event. -/
theorem uniform_matrix_masks_trial (C : QuantumSigningForger) (base : Xofs) (s : Level)
    {a b : ℕ} (ha : 528 ≤ a) (hb : maskPolyBytes s ≤ b) :
    ((PMF.uniformOfFintype (PublicMatrix s)).bind fun A =>
      (PMF.uniformOfFintype (MaskTable s)).bind fun masks =>
        (base.sampleWithMasks ha hb masks).bind fun H => C.programmedTrial s H A) =
      (base.uniformPrefixes a b).bind (C.matrixTrial s) := by
  simp only [← PMF.bind_bind (PMF.uniformOfFintype (MaskTable s)),
    Xofs.uniform_sampleWithMasks]
  rw [PMF.bind_comm]
  simp only [C.uniform_programmedTrial]

/-- The original finite random-XOF strong-forgery game equals the execution with independent
uniform matrix and signed-mask table. The sampled widths cover the literal mask addresses and
the full 894-byte matrix prefixes, in addition to the shorter Algorithm 34 reads. -/
theorem randomPrefixGame_eq_matrix_masks (C : QuantumSigningForger) (base : Xofs) (s : Level)
    {a b : ℕ} (ha : 528 ≤ a) (hb : 894 ≤ b) :
    let hm : maskPolyBytes s ≤ b := (show maskPolyBytes s ≤ 894 by cases s <;> decide).trans hb
    C.randomPrefixGame s base a b =
      (PMF.uniformOfFintype (PublicMatrix s)).bind fun A =>
        (PMF.uniformOfFintype (MaskTable s)).bind fun masks =>
          (base.sampleWithMasks ha hm masks).bind fun H =>
            (C.programmedTrial s H A).map (·.any SignedMatrixTrial.wins) := by
  intro hm
  rw [C.randomPrefixGame_eq_matrixTrial s base (by omega) hb, ← PMF.map_bind,
    ← C.uniform_matrix_masks_trial base s ha hm]
  simp only [PMF.map_bind]

/-- The SHAKE128 matrix installation leaves the entire SHAKE256 stream from the supplied mask
table intact. Thus even a seed selected after earlier coherent queries or signing replies reads
the very same coefficients at every counter of a surviving trial. -/
theorem expandMask_of_mem_programmedTrial (C : QuantumSigningForger) {s : Level}
    {a b : ℕ} {base H : Xofs} {ha : 528 ≤ a} {hb : maskPolyBytes s ≤ b} {masks : MaskTable s}
    (hH : H ∈ (base.sampleWithMasks ha hb masks).support) {A : PublicMatrix s}
    {u : SignedMatrixTrial s} (hu : some u ∈ (C.programmedTrial s H A).support)
    (seed : FixedBytes 64) (κ : ℕ) (i : Fin s.params.ℓ) (j : Fin 256) :
    (((u.xofs.expandMask s seed.toList κ).get i).get j) =
      ((masks (maskAddress seed (κ + i.val)) j).val : ZMod 8380417) := by
  simpa only [Xofs.expandMask, (C.verified_programmedTrial hu).1] using
    Xofs.expandMask_of_mem_sampleWithMasks hH seed κ i j

end QuantumSigningForger

end Cslib.Crypto.MLDSA.FIPS204
