/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.PedersenCommitment.Concrete
import CslibFrontier.Crypto.Computational.PietrzakVDF.Scheme
import CslibFrontier.Crypto.Computational.SchnorrNIZK.PoK
import CslibFrontier.Crypto.Protocols.BCS.Basic
import CslibFrontier.Crypto.Protocols.FRI.DeepALI
import CslibFrontier.Crypto.Protocols.FRI.JohnsonSoundness
import CslibFrontier.Crypto.Protocols.Ligero.ComposedIOPSound
import CslibFrontier.Crypto.Protocols.NovaFolding
import CslibFrontier.Crypto.Protocols.Plookup
import CslibFrontier.Crypto.Protocols.PolynomialCommitment.LigeroEvalIOP
import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Pedersen.Asymptotic
import CslibFrontier.Crypto.Protocols.SigmaProtocol.Lyubashevsky
import CslibFrontier.Crypto.Protocols.Spartan.AffineIOP
import CslibFrontier.Crypto.Protocols.TreeSpecialSound.RomExtract

/-!
# Collected results: Zero-knowledge proofs, IOPs, commitments, and VDFs atlas

Library-original (`original := true`, `sources := []`) result registry entries covering Pedersen
commitment sharpness and converse binding, word-level Pedersen VSS binding, signed-unit Pietrzak
VDF efficiency and completeness, exact-`PMF` uniform-box Lyubashevsky identification, constructive
1-round ROM tree-special-soundness extraction, word-level Schnorr NIZK proof of knowledge,
standalone Plookup, algebraic Nova relaxed R1CS folding, deterministic and standard-model BCS table
binding, smooth FRI, DEEP-ALI, composed Sumcheck+Ligero, prover-committed Ligero evaluation IOPs,
and the sparse affine Spartan+Spark witness-oracle IOP.
-/

section
open Cslib.Crypto.PrimeOrderGroupFamily

register_result "pedersen-commitment-hiding-sharpness-and-converse-dl" where
  title := "Hiding sharpness, 1/m tightness, and converse DL binding reduction for Pedersen \
    commitments"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    isPPT_pedersenZeroKeyHidingAdversary,
    advantage_pedersenHidingForKey_zero_eq_one,
    inv_sub_le_advantage_pedersenHidingGame,
    isPPTOn_pedersenEquivocatorOfDL,
    succProbability_discreteLogGame_le_bindingGame_pedersenKeyDistProb_add
  ]
  scope := "Library-original concrete sharpness, tightness, and converse binding results over any \
    `PrimeOrderGroupFamily` `F` and arbitrary `setup : ℕ → PMF F.Desc`, complementing \
    `pedersen-commitment-hiding`, `pedersen-commitment-hiding-native`, and \
    `pedersen-commitment-binding` in `Entries.lean` (background context: Pedersen 1991, Section 3, \
    Theorem 3.1; Boneh–Shoup 2023, Section 10.6.1, Theorem 10.4). Certifies that the uniform \
    strict-PPT adversary `pedersenZeroKeyHidingAdversary` achieves advantage `1` at `h = 0` in \
    `F.pedersenScheme.hidingForKey ⟨d, 0⟩` for every `d` and `n` (proving `h ≠ 0` is sharp even \
    under fair-coin commitment sampling) and advantage at least `(M : ℝ≥0)⁻¹ - 4 / 2 ^ n` in \
    `F.pedersenScheme.hidingGame (F.pedersenKeyDistProb setup)` whenever every `d` in \
    `(setup n).support` has `F.order d ≤ M` (proving the `1 / m` term is tight). Also certifies \
    that `pedersenEquivocatorOfDL` preserves uniform strict PPT whenever `decodeDesc` is \
    polynomial-time (`ComputableInPolyTime decodeDesc encBits F.encDesc`) and `dlSolver` is \
    `IsPPTOn F.encDiscreteLogInput encBits`, and proves the single-parameter converse bound \
    `discreteLogGame ≤ bindingGame (pedersenKeyDistProb setup) + (m : ℝ≥0)⁻¹ + 1 / 2 ^ n` whenever \
    `0 < m` and every `d ∈ (setup n).support` satisfies `m ≤ F.order d` and \
    `decodeDesc (F.encDesc d) = d`."
  review := .agentReviewed
  reviewNote := "Reviewed by reviewer-assure-d05 (Gemini separate-context agent check; 0 human \
    reviews; not human review) on 2026-12-23 at commit aac324fae6 of library-original (original := \
    true; no external source locators claimed) Pedersen commitment zero-key hiding sharpness, 1/m \
    tightness, and converse DL binding reduction theorems (all five registered theorems) in \
    CslibFrontier.Crypto.Computational.PedersenCommitment.Concrete. Title and scope accurately \
    match the group-family statements and decodeDesc / order-bound hypotheses."

end

section
open Cslib.Crypto.Protocols.SecretSharing.Shamir.Pedersen

register_result "pedersen-vss-word-level-dl-binding" where
  title := "Word-level asymptotic discrete-logarithm binding reduction for Pedersen VSS"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    isPPTOn_vssToDLWord,
    succProbability_bindingGame_le_discreteLogGame,
    negligible_bindingGame_of_discreteLog
  ]
  scope := "Library-original word-level asymptotic computational binding formulation extending \
    `Shamir.Pedersen.Concrete` (related to #5684; background context: Pedersen 1991, Section 3, \
    Theorem 3.1 and Sections 4–6; Boneh–Shoup 2023, Sections 10.5 and 10.6.1). Over any \
    `PrimeOrderGroupFamily` `F`, arbitrary `setup : ℕ → PMF F.Desc`, and arbitrary \
    `threshold : F.Desc → ℕ`, `bindingGame` draws `d ← setup n` and exact uniform \
    `α ← PMF.uniformOfFintype (ZMod (F.order d))` (not fair-coin `sampleExp`), passes \
    `(d, F.encode d (α • F.generator d))` to any uniform strict-PPT equivocator `A` \
    (`IsPPTOn F.encDiscreteLogInput encWordEquivocation`), and checks `WordEquivocation.Valid` \
    (encoded commitments `[C_0, ..., C_t]` and two openings of at least `t + 1` valid Pedersen \
    shares at distinct nodes modulo `F.order d`, permitting node `0`, whose Lagrange-reconstructed \
    secrets at `0` disagree modulo `F.order d`). Certifies the uniform strict-PPT reduction \
    `vssToDLWord F A`, tight zero-loss per-parameter bound, and asymptotic negligible binding \
    failure under `PrimeOrderGroupFamily.DiscreteLog`. Does not formalize threshold VSS privacy, \
    robustness, or Pedersen 1991 Sections 4–6."
  review := .agentReviewed
  reviewNote := "Reviewed by reviewer-assure-d05 (Gemini separate-context agent check; 0 human \
    reviews; not human review) on 2026-12-23 at commit aac324fae6 of library-original (original := \
    true; no external source locators claimed) word-level Pedersen VSS discrete-log binding \
    reduction theorems (all three registered theorems) in \
    CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Pedersen.Asymptotic. Title and scope \
    accurately state word-level binding only, exact uniform α, and exclusion of VSS privacy."

end

register_result "pietrzak-vdf-word-level-signed-unit-completeness" where
  title := "Word-level signed-unit Pietrzak VDF polynomial-time efficiency and completeness"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.PietrzakVDF.computableInPolyTime_wordEval,
    Cslib.Crypto.PietrzakVDF.computableInPolyTime_wordVerify,
    Cslib.Crypto.PietrzakVDF.wordVerify_wordProve,
    Cslib.Crypto.PietrzakVDF.pietrzakInteractive_complete,
    Cslib.Crypto.PietrzakVDF.isOraclePPTOn_wordFSVerify,
    Cslib.Crypto.PietrzakVDF.isOraclePPTOn_wordFSProve,
    Cslib.Crypto.PietrzakVDF.wordPietrzakFS_complete
  ]
  scope := "Library-original word-level instantiation of Pietrzak's recursive-halving VDF \
    (background motivation: Pietrzak 2019 and Boneh–Bünz–Fisch 2018, metadata-only without \
    primary-PDF inspection) over the full signed-unit quotient \
    `SignedUnit N := (ZMod N)ˣ ⧸ {±1}` (order `φ(N) / 2` for `N ≥ 3`, index-2 larger than the \
    Blum safe-prime quadratic-residue subgroup `QR_N^+` and containing a nontrivial order-2 \
    element for every odd composite `N = p * q`). Certifies deterministic polynomial-time \
    `wordVerify` and uniform strict oracle-PPT `wordFSVerify` in unary round count `k` (and unary \
    `w` for Fiat–Shamir) without bounding `2 ^ k` (`O(log T)` verification), deterministic \
    polynomial-time `wordEval` and uniform strict oracle-PPT `wordFSProve` under \
    `ComputableInPolyTime rounds encUnary encUnary` and \
    `PolyBounded id (fun n => 2 ^ rounds n)`, plus deterministic (`wordVerify_wordProve`, \
    requiring `isSignedUnit N x = true` and `r.length = k`), interactive \
    (`pietrzakInteractive_complete`), and Fiat–Shamir lazy-ROM (`wordPietrzakFS_complete`, for \
    any initial cache `cache : List (List Bool × BitString w)`) completeness. Proves efficiency \
    and completeness only: Fiat–Shamir soundness (which in `PietrzakVDF.Security` rests on the \
    library-novel `SignedLowOrderHard`) and VDF sequentiality (parallel-depth lower bounds) are \
    out of scope."
  review := .agentReviewed
  reviewNote := "Reviewed by reviewer-assure-d05 (Gemini separate-context agent check; 0 human \
    reviews; not human review) on 2026-12-23 at commit aac324fae6 of library-original (original := \
    true; no external source locators claimed) word-level signed-unit Pietrzak VDF efficiency and \
    completeness theorems (all seven registered theorems) in \
    CslibFrontier.Crypto.Computational.PietrzakVDF.Scheme. Title and scope accurately state \
    SignedUnit N := (ZMod N)ˣ ⧸ {±1}, polynomial-time efficiency and completeness only, and \
    exclusion of soundness and sequentiality."

section
open Cslib.Crypto.Protocols.SigmaProtocol

register_result "lyubashevsky-abort-identification-and-sis-fork-extraction" where
  title := "Exact-PMF uniform-box Lyubashevsky identification, non-abort HVZK, and SIS fork bounds"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    lyubashevsky_nonAbortComplete,
    lyubashevsky_acceptedTranscript_none_le,
    lyubashevsky_specialSoundness,
    lyubashevsky_nonAbortSpecialHVZK,
    lyubashevskyForkToSIS,
    lyubashevsky_fork_success_le_sis_add
  ]
  scope := "Library-original exact-`PMF` and finite-probability formalization combining \
    Lyubashevsky's lattice identification protocol (background motivation: Lyubashevsky 2009, \
    Lyubashevsky 2012) with Dilithium-style uniform-box rejection sampling (Ducas et al. 2018) \
    over `ZMod q` matrices `(A, T)` of sizes `n × m` and `n × k`, integer secrets `S` with \
    `|S i j| ≤ η`, and binary challenges `BitString k`. Proves non-abort completeness for any \
    `A S = T`, abort probability `≤ 2 * m * β / (2 * γ + 1)` and exact `PMF` non-abort special \
    HVZK under `β ≤ γ` and `k * η ≤ β`, relaxed `[A | T]` SIS special soundness with bound \
    `max (2 * (γ - β)) 1`, homogeneous `A`-kernel SIS fork extraction with bound \
    `2 * (γ - β) + k * η` when `z - z' ≠ S *ᵥ (ĉ - ĉ')`, and (for `[NeZero q]`) the \
    public-key-only fork-to-SIS probability bound with explicit secret-prediction loss \
    `k * q ^ n / (2 * η + 1) ^ m`. Exact `PMF` / finite-probability statements only (no PPT \
    sampler certification, hardness assumption, or random-oracle EUF-CMA claim here; \
    machine-backed efficiency certificates live separately in \
    `SigmaProtocol.Lyubashevsky.Efficient` and `Lyubashevsky.Signature.Efficient`)."
  review := .agentReviewed
  reviewNote := "Reviewed by reviewer-assure-d05 (Gemini separate-context agent check; 0 human \
    reviews; not human review) on 2026-12-23 at commit aac324fae6 of library-original (original := \
    true; no external source locators claimed) exact-PMF uniform-box Lyubashevsky identification, \
    non-abort HVZK, and SIS fork-extraction theorems (all six registered theorems) in \
    CslibFrontier.Crypto.Protocols.SigmaProtocol.Lyubashevsky. Title and scope accurately disclose \
    exact-PMF finite-probability framing and explicit norm/abort bounds."

end

register_result "tree-special-sound-1-round-rom-extractor" where
  title := "Constructive 1-round raw-tape classical-ROM tree-special-soundness extractor bounds"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.TreeSpecialSound.romTreeExtract1_expected_runs_le,
    Cslib.Crypto.Protocols.TreeSpecialSound.romTreeExtract1_prob_ge,
    Cslib.Crypto.Protocols.TreeSpecialSound.romTreeExtract1_truncated_half_loss
  ]
  scope := "Library-original information-theoretic analysis of the constructive 1-round \
    classical-ROM extractor `romTreeExtract1` (background motivation: Attema–Fehr–Klooß 2022 and \
    Bellare–Neven 2006, whose primary PDFs were not inspected; multi-round ROM extraction remains \
    open under #12979). Over any finite nonempty `[Fintype H] [Nonempty H] [DecidableEq H]`, \
    arbitrary initial-state law `first : PMF S`, and raw `OracleComp` prover \
    `P : S → OracleComp (fun _ : Query => H) (Option ℕ × β)` outputting a named query index \
    against presampled `Fin Q → H` answers, proves an unconditional expected prover-execution \
    bound `≤ 1 + Q * (k - 1)`, a `Q`-query extraction probability lower bound \
    `romNamedAcceptProb - Q * (k - 1) / |H| ≤ Pr[Extracted]`, and a worst-case Markov-truncated \
    half-loss bound `ε' / 2 ≤ Pr[Extracted ∧ cost ≤ maxRuns]` for any \
    `0 < ε' ≤ romNamedAcceptProb - Q * (k - 1) / |H|` and \
    `maxRuns ≥ 2 * (1 + Q * (k - 1)) / ε'`. Non-PPT `PMF` extractor with no machine-time bound; \
    consistent lazy-RO wrapping (`Q → Q + 1`) lives separately in \
    `TreeSpecialSound.RomLazyWrapper`."
  review := .agentReviewed
  reviewNote := "Reviewed by reviewer-assure-d05 (Gemini separate-context agent check; 0 human \
    reviews; not human review) on 2026-12-23 at commit aac324fae6 of library-original (original := \
    true; no external source locators claimed) 1-round raw-tape classical-ROM \
    tree-special-soundness extractor theorems (all three registered theorems) in \
    CslibFrontier.Crypto.Protocols.TreeSpecialSound.RomExtract. Title and scope accurately \
    disclose presampled Fin Q → H answers, non-PPT PMF extraction, and exact query/Markov bounds."

section
open Cslib.Crypto.PrimeOrderGroupFamily

register_result "schnorr-nizk-rom-proof-of-knowledge-from-dl" where
  title := "Uniform strict-PPT plain-ROM Schnorr NIZK proof-of-knowledge extraction and random-key \
    unforgeability from discrete log"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    isPPTOn_schnorrNIZKPokExtractor,
    succProbability_wordNIZKPokGameOn_bound,
    exists_schnorrNIZKPokExtractor,
    isPPTOn_schnorrNIZKPokForkingAdversary,
    succProbability_wordNIZKPokGame_bound,
    DiscreteLog.negligible_wordNIZKPokGame
  ]
  scope := "Library-original instance-scoped word-level certification of plain random-oracle \
    Schnorr NIZK proof-of-knowledge extraction and random-key direct-attack unforgeability \
    (background motivation: Fiat-Shamir 1986, Bellare-Neven 2006 Lemma 1, and Boneh-Shoup 2023 \
    Sections 19.6.1 and 20.3.3-20.3.4; non-Schnorr protocols, adaptive prover-chosen statements \
    over non-decodable group families, and auxiliary-input extraction remain open under #5293, \
    while adaptive simulation-extractability and witness-gated real-prove extraction over \
    `DecodablePrimeOrderGroupFamily` live in `SchnorrNIZK.Security`). Over any \
    `PrimeOrderGroupFamily` `F`, separates two results for `d`-aware single-channel uniform \
    oracle-PPT word provers (`IsOraclePPTOn F.encDiscreteLogInput (encProd encBits encBits)`): \
    (1) unconditional per-statement extraction (`wordNIZKPokGameOn`, `wordNIZKExtractGame`, \
    `isPPTOn_schnorrNIZKPokExtractor`, `succProbability_wordNIZKPokGameOn_bound`, \
    `exists_schnorrNIZKPokExtractor`), certifying a uniform strict-PPT `Option (List Bool)` \
    extractor distinguishing fork failure (`none`) from witness `0` (`some []`) with \
    `ε ≤ (Q n + 1) / 2 ^ width n + √((Q n + 1) * ε')` at every group description `d` within a \
    polynomial description-length cap with `2 ^ width n ≤ F.order d` and every canonical statement \
    `u : F.Carrier d` (malformed words outside `Set.range (F.encode d)` are not rejected by \
    `encodeSchnorrVerify`), with no `DiscreteLog` assumption or key averaging; and (2) random-key \
    direct-attack unforgeability (`wordNIZKPokGame`, `isPPTOn_schnorrNIZKPokForkingAdversary`, \
    `succProbability_wordNIZKPokGame_bound`, `DiscreteLog.negligible_wordNIZKPokGame`), sampling \
    `d ← setup n` and `(pk, _) ← schnorrSigKeyGen n d` and passing `(d, pk)` to the prover, \
    yielding concrete bound `(B + 1) / 2 ^ width n + √((B + 1) * discreteLogGame) + 1 / 2 ^ n` \
    and asymptotic negligible success under `F.DiscreteLog setup`, a polynomial bound on \
    `(F.encDesc d).length` on `(setup n).support`, `ComputableInPolyTime width encUnary encUnary`, \
    `∀ n, ∀ d ∈ (setup n).support, 2 ^ width n ≤ F.order d`, and `Negligible (1 / 2 ^ width n)`."
  review := .recorded

end

register_result "plookup-bivariate-identity-and-schwartz-zippel-soundness" where
  title := "Standalone Plookup bivariate polynomial equivalence and Schwartz–Zippel soundness"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.Plookup.exists_plookup_polyIdentity_of_subset,
    Cslib.Crypto.Protocols.Plookup.plookup_polyIdentity_iff,
    Cslib.Crypto.Protocols.Plookup.toOuterMeasure_plookupEval_eq_le
  ]
  scope := "Standalone library-original algebraic and information-theoretic building block \
    (background motivation: Gabizon–Williamson 2020, Schwartz 1980, and Zippel 1979; primary texts \
    were not inspected for section or theorem locators). Proves constructive existence of a merged \
    vector `s : Fin (n + d + 2) → F` realizing `plookupLHS f t = plookupRHS s` over any \
    `[CommRing F]` when `∀ i, f i ∈ Set.range t`, exact equivalence `plookup_polyIdentity_iff` \
    over any integral domain `[CommRing F] [IsDomain F]` for lookup tables `t : Fin (d + 2) → F` \
    of length `≥ 2` (the `|t| ≥ 2` guard is sharp), and the information-theoretic \
    `2 * (n + d + 1) / |F|` soundness bound over uniform `(β, γ) : F × F` for any finite integral \
    domain `[Fintype F]` when `∃ i, f i ∉ Set.range t` and `(f, t, s)` are fixed non-adaptively \
    before sampling `(β, γ)`. Subgroup PIOP compilation lives in `Plookup.SubgroupIOP`; \
    polynomial commitment compilation, PPT efficiency, and zero-knowledge blinding are out of \
    scope."
  review := .agentReviewed
  reviewNote := "Reviewed by reviewer-assure-d05 (Gemini separate-context agent check; 0 human \
    reviews; not human review) on 2026-12-23 at commit aac324fae6 of library-original (original := \
    true; no external source locators claimed) standalone Plookup bivariate polynomial equivalence \
    and Schwartz–Zippel soundness theorems (all three registered theorems) in \
    CslibFrontier.Crypto.Protocols.Plookup. Title and scope accurately disclose |t| ≥ 2, \
    integral-domain/non-adaptive hypotheses, and exclusion of PIOP/PCS/ZK layers."

register_result "nova-relaxed-r1cs-folding-and-accumulator-completeness" where
  title := "Algebraic Nova relaxed R1CS folding, 3-challenge extraction, and iterated accumulator \
    folding"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.NovaFolding.extractDL_of_dlRelation,
    Cslib.Crypto.Protocols.NovaFolding.nova_fold_complete,
    Cslib.Crypto.Protocols.NovaFolding.nova_fold_threeChallenge_extract,
    Cslib.Crypto.Protocols.NovaFolding.nova_ivc_step_invariant,
    Cslib.Crypto.Protocols.NovaFolding.novaIVCFold_fst_eq_verifierFold
  ]
  scope := "Library-original algebraic formalization (background motivation: \
    Kothapalli–Setty–Tzialla 2022, Pedersen 1991 Section 3, and Valiant 2008; primary PDFs of \
    Kothapalli–Setty–Tzialla 2022 and Valiant 2008 were not inspected for locators) of vector-\
    Pedersen-committed relaxed R1CS folding over any `[AddCommGroup G] [Module (ZMod q) G]`. \
    Proves discrete-log extraction `extractDL_of_dlRelation` in a `PrimeOrderGroupFamily` from a \
    vanishing linear relation with `rel.b ≠ 0` and known exponents `(γW, γE)`, exact folding \
    completeness for every `r : ZMod q` (`nova_fold_complete`), deterministic 3-challenge \
    Vandermonde extraction for prime `q` (`[Fact q.Prime]`, `nova_fold_threeChallenge_extract`, \
    returning either valid witnesses `(W₁, W₂, T, rT)` or a nontrivial `DLRelation` with \
    `rel.aW ≠ 0` and `rel.aE = 0`), iterated `N`-step accumulator-folding completeness over lists \
    of standard R1CS steps (`nova_ivc_step_invariant`), and verifier transcript replay equivalence \
    (`novaIVCFold_fst_eq_verifierFold`). Deterministic algebraic layer only: does not formalize \
    state-transition chaining `z_{i+1} = F(z_i)`, recursive verifier arithmetization, cycles of \
    curves, IVC knowledge soundness, Fiat–Shamir ROM compilation, computational PPT reductions, \
    or zero-knowledge blinding."
  review := .agentReviewed
  reviewNote := "Reviewed by reviewer-assure-d05 (Gemini separate-context agent check; 0 human \
    reviews; not human review) on 2026-12-23 at commit aac324fae6 of library-original (original := \
    true; no external source locators claimed) algebraic Nova relaxed-R1CS folding, deterministic \
    3-challenge Vandermonde extraction, and iterated accumulator-folding theorems (all five \
    registered theorems) in CslibFrontier.Crypto.Protocols.NovaFolding. Title and scope accurately \
    restrict to the deterministic algebraic layer without cycle-of-curves IVC recursion or ZK \
    claims."

register_result "bcs-transform-completeness-and-table-binding" where
  title := "Deterministic BCS transform completeness, Merkle binding dichotomy, and standard-model \
    table binding"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.BCS.bcsVerify_bcsProve_of_iopVerify,
    Cslib.Crypto.Protocols.BCS.bcs_sound_or_merkleCollision,
    Cslib.Crypto.Protocols.BCS.isPPT_bcsTableCollisionFinder,
    Cslib.Crypto.Protocols.BCS.succProbability_bcsTableBindingGame_le,
    Cslib.Crypto.Protocols.BCS.CollisionResistant.bcsTableBinding_negligible
  ]
  scope := "Library-original deterministic and standard-model formalization of the fixed-round \
    `r`, fixed-depth `d` (`2 ^ d`-entry `OracleTable`) Ben-Sasson–Chiesa–Spooner transform \
    (background motivation: Ben-Sasson–Chiesa–Spooner 2016 and Chiesa–Yogev 2024 Chapter 25, \
    Construction 25.1.1 and Remark 25.1.3; adaptive ROM soundness and straight-line knowledge \
    soundness are separately registered as `bcs-rom-of-state-restoration` in \
    `Entries/BCSStateRestoration.lean`, while rewinding state-restoration knowledge soundness, \
    privacy salts, and BCS zero knowledge remain open in #6042). Proves exact completeness \
    whenever the underlying IOP verifier accepts the honest prover's tables at the derived \
    Fiat–Shamir challenges and all digests of `H k` share one length `ℓ` \
    (`bcsVerify_bcsProve_of_iopVerify`), deterministic Merkle-collision vs. IOP-acceptance \
    dichotomy for injective `encSym` against pre-committed tables \
    (`bcs_sound_or_merkleCollision`), uniform strict-PPT collision-finder certification \
    (`isPPT_bcsTableCollisionFinder`) for polynomial-time `H` (with `(H k x).length = k.length`), \
    `iop.queries`, and `hFS`, tight zero-loss reduction `succProbability_bcsTableBindingGame_le`, \
    and asymptotic standard-model committed-table binding under `CollisionResistant H`."
  review := .agentReviewed
  reviewNote := "Reviewed by reviewer-assure-d05 (Gemini separate-context agent check; 0 human \
    reviews; not human review) on 2026-12-23 at commit aac324fae6 of library-original (original := \
    true; no external source locators claimed) deterministic BCS transform completeness, \
    Merkle-collision dichotomy, and standard-model table-binding theorems (all five registered \
    theorems) in CslibFrontier.Crypto.Protocols.BCS.Basic. Title and scope accurately disclose \
    fixed-round fixed-depth framing, standard-model CollisionResistant H, and open privacy-salt/ZK \
    items."

section
open Cslib.Crypto.Protocols.FRI

register_result "smooth-fri-unconditional-unique-and-johnson-soundness" where
  title := "Unconditional single-word smooth FRI IOP and BCS ROM soundness with explicit constants"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    friSmoothIOP_interactiveGame_le_of_unique,
    friSmoothBCS_romSoundness_bound_of_unique,
    friSmoothIOP_interactiveGame_le_of_johnson,
    friSmoothIOP_rbrSound_of_johnson,
    friSmoothBCS_romSoundness_bound_of_johnson
  ]
  scope := "Library-original unconditional soundness bounds for single-word (`OracleTable d F`) \
    smooth `2 ^ stepLog i`-to-1 FRI IOPs `friSmoothIOP` over finite fields \
    `[Field F] [Fintype F] [DecidableEq F]` (background motivation: \
    Ben-Sasson–Bentov–Horesh–Riabzev 2018, Ben-Sasson–Carmon–Ishai–Kopparty–Saraf 2020 JACM \
    Lemma 8.2 / Theorem 8.3, Ben-Sasson–Chiesa–Spooner 2016, and Chiesa–Yogev 2024; batched FRI \
    lives in `FRI.BatchJohnsonSoundness`). Discharges curve proximity-gap premises unconditionally \
    in both the unique-decoding regime (`2 * e + params.dim 0 ≤ 2 ^ params.d`, yielding \
    telescoping interactive commit error `(2 ^ d - 2 ^ (d - totalLog)) / |F|` plus query error \
    `((2 ^ d - e - 1) / 2 ^ d) ^ q`) and the Johnson-bound regime (`1 ≤ mJ` and \
    `(e : ℝ) / 2 ^ d ≤ 1 - √ρ - √ρ / (2 * mJ)`), proving interactive IOP soundness, \
    round-by-round soundness, and two-channel BCS ROM soundness (for left-invertible \
    `decSym` / `encSym` and query-bounded provers with budgets `t_FS`, `Q_MT`, using \
    `friSmoothRBRError` per round; information-theoretic query-bounded model with no runtime \
    bound). Johnson-regime bounds use this library's original explicit Siegel-interpolation \
    constants (`1800 * (mJ + 1) ^ 6 * ...` for all `mJ ≥ 1`), which are not uniformly smaller at \
    small `mJ` than JACM Lemma 8.2 / Theorem 8.3's batched-FRI constants (exact correspondence \
    with JACM Theorem 8.3's displayed error expression remains open under #5968)."
  review := .agentReviewed
  reviewNote := "Reviewed by reviewer-assure-d05 (Gemini separate-context agent check; 0 human \
    reviews; not human review) on 2026-12-23 at commit aac324fae6 of library-original (original := \
    true; no external source locators claimed) unconditional single-word smooth FRI IOP and \
    two-channel BCS ROM soundness theorems (all five registered theorems) in \
    CslibFrontier.Crypto.Protocols.FRI.JohnsonSoundness. Title and scope accurately disclose \
    unique-decoding and Johnson-regime hypotheses and library-original explicit Siegel constants."

register_result "deep-ali-coset-folding-and-out-of-domain-soundness" where
  title := "Arbitrary-arity coset-folding correlated agreement and DEEP-ALI + batched FRI soundness"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    toOuterMeasure_foldWord_reedSolomon_close_le_unique,
    toOuterMeasure_foldWord_reedSolomon_weighted_agree_le_johnson_exact,
    deepALIGame_honest_eq_pure_true,
    deepALIGame_le_of_unique,
    deepALIGame_le_of_johnson_eta
  ]
  scope := "Library-original formalization (background motivation: \
    Ben-Sasson–Goldberg–Kopparty–Saraf 2020, Ben-Sasson–Carmon–Ishai–Kopparty–Saraf 2020, \
    Ben-Sasson–Bentov–Horesh–Riabzev 2018, and Johnson 1962; internal theorem and page locators \
    of DEEP-FRI were not verified against the primary PDF). Proves standalone single-step \
    `a`-to-1 coset-folding soundness over `[Field F] [Fintype F] [DecidableEq F]` for arbitrary \
    positive arity `a` with `g ≠ 0`, `(a : F) ≠ 0`, `0 < N`, and `IsPrimitiveRoot ω (a * N)` in \
    both the unique-decoding regime (`2 * (e / a) + k ≤ N`, bound `((a - 1) * N) / |F|`) and the \
    exact integer-weighted Guruswami–Sudan Johnson regime (`1 ≤ k`, `1 ≤ m_GS`, `0 < M₀`, \
    pointwise/sum weight bounds `W i ≤ M₀` and `∑ W i ≤ W_tot`, \
    `k ≤ (B + 1 + a * M₀ - 1) / (a * M₀)`, interpolation and root bounds `hinterp` / `hroot`, \
    bound `johnsonCurveBound / |F|`). Also proves perfect completeness and unconditional adaptive \
    interactive soundness of `deepALIGame` composed with `friSmoothBatchIOP` over unsatisfiable \
    `DeepALISystem` in the unique-decoding regime (`2 * e + (sys.params.dim 0 + 1) ≤ 2 ^ d`) and \
    the `1 - √ρ - η` Johnson list-decoding regime (`0 < η`, `√ρ + η ≤ α ≤ 1`, \
    `dim 0 + 1 ≤ ⌈α * 2 ^ d⌉₊`, `2 ^ d * dim 0 < ⌈α * 2 ^ d⌉₊ ^ 2`), using this library's \
    original explicit Siegel-interpolation batched-FRI constants \
    (`friSmoothBatchJohnsonEtaCommitError`) against information-theoretic interactive prover \
    strategies with no runtime bound."
  review := .agentReviewed
  reviewNote := "Reviewed by reviewer-assure-d05 (Gemini separate-context agent check; 0 human \
    reviews; not human review) on 2026-12-23 at commit aac324fae6 of library-original (original := \
    true; no external source locators claimed) arbitrary-arity coset-folding correlated agreement \
    and DEEP-ALI + batched FRI completeness and soundness theorems (all five registered theorems) \
    in CslibFrontier.Crypto.Protocols.FRI.DeepALI. Title and scope accurately disclose arity, \
    unique/Johnson-eta hypotheses, explicit Siegel constants, and information-theoretic provers."

end

register_result "composed-sumcheck-ligero-rbr-and-bcs-knowledge-soundness" where
  title := "Composed Sumcheck and Ligero deterministic RBR and BCS ROM knowledge soundness"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.Ligero.composedSumcheckLigeroIOP_rbr_knowledgeSoundness,
    Cslib.Crypto.Protocols.Ligero.composedSumcheckLigeroIOP_rbr_escape_le,
    Cslib.Crypto.Protocols.Ligero.composed_sumcheck_ligero_bcs_rom_bound
  ]
  scope := "Library-original `(μ + 3)`-round composition of Sumcheck with linear/copy/quadratic \
    Ligero compiled via two-channel BCS (background motivation: \
    Ames–Hazay–Ishai–Venkitasubramaniam 2017, Lund–Fortnow–Karloff–Nisan 1992, \
    Ben-Sasson–Chiesa–Spooner 2016, and Chiesa–Yogev 2024; primary-source locators not verified; \
    related to #643). Over `[Field F] [DecidableEq F] [Fintype F]` with `[NeZero n]`, \
    `Function.Injective α`, `1 ≤ k`, `2 * e + k ≤ n`, `2 * k - 1 ≤ n - e`, `n ≤ 2 ^ d`, and \
    arbitrary honest blinding `masks : LigeroBlinding F n rRep`, proves \
    `IOPDeterministicRoundByRoundKnowledgeSoundness` with Round-0 straight-line extractor \
    `composedIopExtract`, unified per-round challenge escape bound \
    `max (dSc / |F|) (max ((n / |F|) ^ rRep) ((gMax / n) ^ t))` where \
    `gMax = max (max (n - e - 1) (e + k - 1)) (johnsonThreshold n k - 1)`, and adaptive \
    straight-line BCS ROM knowledge soundness for any left-invertible symbol codec \
    `(encSym, decSym)` and query-bounded prover (`t_MT`, `t_FS`, opening path lengths `≤ d`) \
    discharging verifier Merkle query cost to `q_V = (μ + 1 + t) * (d + 1)`. Information-theoretic \
    query-bounded provers (no runtime bound); uses deterministic-extraction RBR \
    (`IOPDeterministicRoundByRoundKnowledgeSoundness`, strictly stronger than Chiesa–Yogev \
    Definition 31.1.6)."
  review := .agentReviewed
  reviewNote := "Reviewed by reviewer-assure-d05 (Gemini separate-context agent check; 0 human \
    reviews; not human review) on 2026-12-23 at commit aac324fae6 of library-original (original := \
    true; no external source locators claimed) composed Sumcheck + Ligero deterministic RBR and \
    two-channel BCS ROM knowledge-soundness theorems (all three registered theorems) in \
    CslibFrontier.Crypto.Protocols.Ligero.ComposedIOPSound. Title and scope accurately disclose \
    query-bounded information-theoretic provers and concrete escape/Merkle error terms."

section
open Cslib.Crypto.Protocols

register_result "ligero-column-oracle-eval-iop-and-bcs-knowledge-soundness" where
  title := "Prover-committed column-oracle Ligero evaluation IOP and BCS ROM knowledge soundness"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    rsLigeroEvalIOP_complete,
    rsLigeroEvalIOP_rbrKnowledgeSound,
    rsAffineLigeroEvalBCS_romKnowledgeSoundness,
    rsCurveLigeroEvalBCS_romKnowledgeSoundness,
    rsLigeroPolyEvalIOP_rbrKnowledgeSound,
    rsCurveLigeroPolyEvalBCS_romKnowledgeSoundness
  ]
  scope := "Library-original prover-committed column-oracle Reed–Solomon Ligero bilinear and \
    univariate polynomial evaluation IOP and two-channel BCS compilation (background motivation: \
    Ames–Hazay–Ishai–Venkitasubramaniam 2017 CCS 2017 Sections 4.1–4.2 pp. 2092–2094, \
    Ben-Sasson–Carmon–Ishai–Kopparty–Saraf 2020, Ben-Sasson–Chiesa–Spooner 2016, and \
    Chiesa–Yogev 2024; unlike CCS 2017 Sections 4.1–4.2 which sample a set of distinct columns, \
    `LigeroIOPChal` samples a uniform `q`-tuple of column indices with replacement). Over \
    `[Field F] [Fintype F] [DecidableEq F]` (`[Semiring F]` for completeness) with `k ≤ 2 ^ d`, \
    `Function.Injective α`, and unique-decoding radius `2 * e + k ≤ 2 ^ d`, proves perfect IOP \
    completeness, deterministic straight-line RBR knowledge soundness \
    (`IOPDeterministicRoundByRoundKnowledgeSoundness`) via Berlekamp–Welch Round-0 extraction \
    (`rsLigeroEvalExtract` / `rsLigeroPolyExtract`), and adaptive two-channel BCS ROM \
    straight-line knowledge soundness for full-vector affine batching and single-scalar curve \
    batching (for left-invertible `decSym` / `encSym` and query-bounded provers with budgets \
    `t_MT`, `t_FS`, and verifier Merkle budget `q_V`, with no runtime bound). Full \
    `PolyCommitScheme` instantiation with an adversarial ROM binding game, quadratic constraint \
    checks, and zero-knowledge row masking are out of scope."
  review := .agentReviewed
  reviewNote := "Reviewed by reviewer-assure-d05 (Gemini separate-context agent check; 0 human \
    reviews; not human review) on 2026-12-23 at commit aac324fae6 of library-original (original := \
    true; no external source locators claimed) prover-committed column-oracle Reed–Solomon Ligero \
    evaluation IOP and two-channel BCS ROM knowledge-soundness theorems (all six registered \
    theorems) in CslibFrontier.Crypto.Protocols.PolynomialCommitment.LigeroEvalIOP. Title and \
    scope accurately disclose with-replacement column queries, unique-decoding radius, and no \
    runtime bound."

end

register_result "spartan-spark-sparse-affine-polynomial-iop" where
  title := "Sparse affine public-input Spartan+Spark witness-oracle IOP completeness and RBR \
    knowledge soundness"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.Spartan.spartanSparkIOP_complete,
    Cslib.Crypto.Protocols.Spartan.spartanSparkIOP_rbrKnowledgeSound,
    Cslib.Crypto.Protocols.Spartan.spartanSparkIOP_knowledgeSound_le,
    Cslib.Crypto.Protocols.Spartan.spartanSparkIOP_sound_le
  ]
  scope := "Library-original intermediate witness-oracle-only IOP (not the full holographic \
    Spartan PIOP) composing the 4-stage R1CS-to-Sumcheck core reduction (`spartanCore`), three \
    `sparkIOP` offline memory-checking stages, and a single-query ideal multilinear witness \
    polynomial oracle (`mleOracleInterface`) for sparse affine R1CS (`SparseAffineInstance.Sat`) \
    over `[Field F] [Fintype F] [DecidableEq F]` with injective \
    `addrEnc : (Fin (s + 1) → Bool) ↪ F` (background motivation: Setty 2020, CRYPTO 2020, \
    metadata-only without primary-PDF inspection; full holographic PIOP, PCS compilation, \
    zkSNARK/NIZK, and primary-source registration remain open under #13571 and #5293). Proves \
    perfect completeness (`0` error), round-by-round straight-line knowledge soundness \
    (`Verifier.RbrKnowledgeSound`) under `2 ^ k < ringChar F`, and concrete plain-model \
    (`ProbOracleComp OracleSpec.empty`, no runtime bound) knowledge-soundness and language-\
    soundness error bound `(6 * (s + 1) + 1 + 3 * (2 * (2 ^ (s + 1) + 2 ^ k) + 3 * k)) / |F|`. \
    Scope boundary: only the Round-0 witness `w` is placed behind a polynomial evaluation oracle \
    (`spartanSparkExtractor` reads `w` directly from `τ.1`); `SparseAffineInstance` passes \
    `(A, B, C)` directly in the clear with no preprocessed/holographic indexer oracles; each \
    `sparkIOP` stage sends all 6 `SparkMemMsg` tables in full via `OracleInterface.full`, checks \
    the `(2 ^ (s + 1) + 2 ^ k)`-factor fingerprinted grand products (`memCheckLHS`/`memCheckRHS`) \
    directly using `eqTable` with no layered grand-product / product-check sumcheck subprotocol, \
    and directly evaluates the multilinear extensions of `mat.val`, `evalRow`, and `evalCol` in \
    `sparkFinalStep`; `spartanSparkRbrError` therefore excludes grand-product sumcheck error \
    terms; and compiling the witness oracle (or future Spark tables) with a succinct PCS does not \
    yield a succinct verifier without also adding a layered grand-product IOP and \
    preprocessed/holographic matrix commitments. Zero-knowledge blinding (`HVZK`), cryptographic \
    polynomial commitments, Fiat-Shamir ROM compilation, and concrete prover/verifier runtime \
    bounds are also out of scope."
  review := .recorded
