# End-to-End `O*(2^(0.48885 n))` Worst-Case Subset Sum, Exact Subset Product (Zero Factoring), and the Explicit-Alias Sanov Barrier

This package contains a complete, end-to-end 27-module Lean 4 (`v4.36.0`) formalization (`26,790` lines across 27 modules, every file `<= 1,493` lines and max column `<= 100`), proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, zero `admit`, zero `native_decide`, zero `set_option`, and zero `PaperLib` megatheorems. This release also ships the companion manuscript (`paper/`) and standalone exact-`Fraction` Python certifiers and end-to-end verification scripts (`scripts/`).

It delivers **literal end-to-end finite-probability-space randomized decision algorithms** strictly breaking `2^(0.49 n)` down to `O*(2^(0.48885 n))` for both **Worst-Case Subset Sum** and **Worst-Case Exact Subset Product (with ZERO integer factoring of the inputs `a_i` or target `t`)**, together with pure kernel-`decide` Boxcar-10 (`kappa = 1.0340`) quadrature certificates and a standalone information-theoretic Sanov lower bound (`tau <= 0.4798`) for 2-way LSF explicit-alias designs:

1. **Literal End-to-End Worst-Case Subset Sum Decider (`EndToEndSubsetSum.lean`):**
   - Single non-dependent finite joint product probability space `SubsetSumCoins n = (Fin n -> Fin (12 * n)) x Equiv.Perm (Fin n) x {p // p in dyadicPrimePool (aliasLp n)} x AliasCoins n x ChkCoins (dyadicPrimeProd (aliasLp n)) n`.
   - Concrete randomized decision procedure `subsetSumDecider` (never inspecting `SubsetSumHasSolution`) and honest non-negative every-execution work counter `subsetSumWork` charging all five phases plus final exact alias-cancellation and `1 / 2`-threshold comparison.
   - `subsetSumDecider_worstCase_work`: deterministic every-execution work bound `subsetSumWork c inst omega <= C * 2^((48885 / 100000) * n)` for ALL `omega : SubsetSumCoins n` (no expected-time loophole).
   - `subsetSumDecider_correct_prob_ge`: for every `c : Nat`, all `n >= n_0(c)`, `b <= n^c`, and EVERY worst-case instance `inst : SubsetSumInstance n b` (BOTH YES and NO instances, arbitrary `t : Nat`), `unifProb (fun omega => subsetSumDecider c inst omega = SubsetSumHasSolution inst) >= 5 / 6` (error `<= 29 / 192 < 1 / 6` in the low-deficiency regime, `<= 1 / 48` in the high-deficiency regime, and `0` on trivial `sum_i a_i < t` instances).
   - `endToEnd_worstCase_subsetSum_048885`: combined flagship theorem.

2. **Literal End-to-End Worst-Case Exact Subset Product Decider with Zero Factoring (`EndToEndSubsetProduct.lean`):**
   - Single non-dependent finite joint product probability space `SubsetProductCoins n = (Fin n -> Fin (12 * n)) x Equiv.Perm (Fin n) x {p // p in dyadicPrimePool (aliasLp n)} x (Fin (64 * (n + 1)) -> Fin (dyadicPrimeSubOneProd (aliasLp n))) x AliasCoins n x ChkCoins (dyadicPrimeSubOneProd (aliasLp n) * (12 * n^2 + 1)) n`.
   - Concrete randomized decision procedure `subsetProductDecider` (never inspecting `SubsetProductHasSolution`, ZERO integer factoring of `a_i` or `t`) combining Phase 2 multiplicative deficiency DP, Phase 3 Las Vegas primitive-root search (`findPrimRoot`) and BSGS discrete logs (`bsgsDlog`) in `(ZMod P)*`, Phase 4 hard-capped biased `beta = 14 / 37` alias extraction with rational-cleared `ratVal` / `multDiscrepancy` exactness filtering, and Phase 5 hard-capped Boxcar-10 Fourier checksum estimation over `ZMod (P - 1) x ZMod (12 * n^2 + 1)`.
   - `subsetProductDecider_worstCase_work`: deterministic every-execution work bound `subsetProductWork c inst omega <= C * 2^((48885 / 100000) * n)` for ALL `omega : SubsetProductCoins n`.
   - `subsetProductDecider_correct_prob_ge`: for every `c : Nat`, all `n >= n_0(c)`, `b <= n^c`, and EVERY worst-case instance `inst : SubsetProductInstance n b` (`0 < a_i < 2^b`, arbitrary `t : Nat`, BOTH YES and NO instances, ZERO factoring of `a_i` or `t`), `unifProb (fun omega => subsetProductDecider c inst omega = SubsetProductHasSolution inst) >= 5 / 6` (error `<= 30 / 192 < 1 / 6` in the low-deficiency regime, `<= 1 / 48` in the high-deficiency regime, and `0` when `t = 0` or `prod_i a_i < t`).
   - `endToEnd_worstCase_subsetProduct_048885_noFactoring`: combined flagship theorem.

3. **Pure Kernel-`decide` Boxcar-10 (`kappa = 1.0340`) Quadrature & Finite-Circle Certificates (`BoxcarCertificate.lean`, `BoxcarFiniteCircle.lean`):**
   - `boxcar10_prop_3_1_certB` and `boxcar10_finite_circle_lemma_3_2_certB`: pure kernel-`decide` interval-arithmetic proof (zero `native_decide`) of the continuous and finite-circle Boxcar-10 moment bounds supporting Cert B (`tau = 0.48883`, `eta = 0.51759`, total work `O*(2^(0.48885 n))`).
   - `boxcar10_finite_circle_lemma_3_2_certA` and `worstCase_subsetSum_certA_048956`: Cert A (`beta = 1 / 2`, `0.48956 n`) counterpart.

4. **Standalone Explicit-Alias Sanov Information-Theoretic Barrier (`SanovBarrier.lean`, `MainAssembly.lean`):**
   - `explicit_alias_sanov_barrier` and `explicit_alias_sanov_barrier_twoWayLSF`: for ALL `0 < tau <= 0.4798`, ALL `eta >= 1 - tau`, ALL `c >= 0`, and EVERY continuous positive 2-way LSF filtering triple `(f_*, g_*, K)` on the circle, the first filtering moment strictly exceeds `1 - tau`.

## Source & Attribution

- **Title**: *Breaking 2^(0.49n) for Worst-Case Subset Sum and Exact Subset Product (Zero Integer Factoring) via Boxcar-10 Filtering, Biased Alias Extraction, and an Explicit-Alias Sanov Barrier*
- **Author**: Jonas Hertner
- **Copyright**: Copyright (c) 2026 Jonas Hertner.
- **License**: Apache-2.0 (https://www.apache.org/licenses/LICENSE-2.0). Original mathematical proofs and Lean 4 formalization contributed directly by the sole author.

## Module Architecture and Declaration Map (`Papers.subset_sum_product_0488`)

| Module | Lines | Key Public Declarations |
| :--- | ---: | :--- |
| `Isolation.lean` | 467 | `mvv_isolation_card`, `mvv_isolation_prob_twelve_n`, `transformedWeight`, `subsetSum_isolated_target`, `subsetProduct_isolated_target` |
| `PrimeCollisions.lean` | 534 | `primesInDyadic`, `prime_collision_prob_le`, `multDiscrepancy`, `multDiscrepancy_eq_zero_iff_symmDiff`, `multDiscrepancy_dvd_of_dlog_eq`, `multDiscrepancy_prime_collision_bound` |
| `Deficiency.lean` | 1,096 | `monoidDeficiency`, `additiveDeficiency`, `multiplicativeDeficiency`, `perm_prefix_var_le`, `subsetSum_prelim_dichotomy`, `subsetProduct_prelim_dichotomy` |
| `DyadInterval.lean` | 1,133 | Exact dyadic interval arithmetic (`DyadInt`, trig, log, pow2, `rpow`) verified purely in the Lean kernel |
| `BoxcarTables.lean` | 942 | 160-bin Boxcar-10 and Sanov witness rational/dyadic lookup tables |
| `BoxcarScalars.lean` | 1,184 | Pure kernel-`decide` verification of Boxcar-10 Cert B / Cert A and Sanov witness interval inequalities |
| `AnalyticTrapezoid.lean` | 1,493 | Continuous-to-discrete trapezoid error bounds (`circleAvgReal`, Lipschitz and second-derivative error bounds) |
| `BoxcarBase.lean` | 928 | `boxcarR`, `boxcarS`, `boxcarF`, `boxcarG`, `boxcarFk`, `boxcarGk`, `boxcarM2`, circle integrals |
| `BoxcarInnerQuad.lean` | 719 | Inner circle quadrature error bounds for Boxcar-10 normalization and conditional entropy |
| `BoxcarCertificate.lean` | 1,044 | `boxcar10_prop_3_1_certB`, `boxcar10_prop_3_1_certA` |
| `BoxcarFiniteCircle.lean` | 1,119 | `finfStar`, `fingStar`, `finK`, `finU`, `finV`, `boxcar10_finite_circle_lemma_3_2_certB`, `boxcar10_finite_circle_lemma_3_2_certA` |
| `ChecksumEstimator.lean` | 1,254 | `FourierGroup`, `fourierZMod`, `fourierZModProd`, `binChecksum`, `fourier_inversion_checksum`, `conditional_mse_bound`, `checksum_unconditional_mse_bound`, `pattern_sum_error_markov` |
| `AliasExtraction.lean` | 917 | `binEntropy2`, `sparsePairs`, `sharpened_lemma_5_2`, `pairDiscrepancy`, `multSparseDisc`, `bsgs_dlog_cost_bound` |
| `SanovBarrier.lean` | 1,454 | `circleKL`, `twoWayLSFGain`, `gibbs_variational_lower_bound`, `two_way_lsf_sanov_bound`, `explicit_alias_sanov_barrier` |
| `MainAssembly.lean` | 725 | `exact_alias_cancellation`, `worstCase_subsetSum_048885`, `worstCase_subsetProduct_048885_noFactoring`, `worstCase_subsetSum_certA_048956`, `explicit_alias_sanov_barrier_twoWayLSF` |
| `FiniteProbSpace.lean` | 914 | `unifAvg`, `unifProb`, `unifProb_markov`, `unifProb_pi_zmod_cast_dvd`, `isPrimRoot`, `findPrimRoot`, `findPrimRoot_fail_prob_le`, `bsgsDlog`, `bsgsDlog_spec`, `dyadicPrimePool`, `dyadicPrimeProd`, `dyadicPrimeSubOneProd` |
| `BoxcarBlocks.lean` | 1,197 | `GroupSplit`, `groupSplitZMod`, `groupSplitZModProd`, `ChkPat`, `selectBlocks`, `selectBlocks_sampled_dichotomy` |
| `ChecksumFilter.lean` | 1,205 | `ChkCoins`, `chkMatchSet`, `chkMu`, `checksum_coverage_fail_prob_le`, `expected_chkMatchSet_le` |
| `ChecksumWork.lean` | 825 | `chkPatternEst`, `chkRawWork`, `chkWorkCap`, `checksumAlg`, `checksumWork`, `chkWorkCap_le_exp`, `expected_chkRawWork_le` |
| `ChecksumAlgorithm.lean` | 915 | `checksumAlg_spec` (joint Phase 5 abort + `>= 1 / 4` error probability `<= 1 / 32` across all `<= 12 n^2 + 1` targets) |
| `AliasCore.lean` | 1,284 | Phase 4 Cert B parameters (`aliasM`, `aliasS0`, `aliasLq`, `aliasLp`, `aliasNumTrials`), `AliasCoins`, `ratVal`, `ratTgt`, `perm_s0_deficiency_prob_ge`, `mod_prime_bucket_hit_prob_ge` |
| `AliasEngine.lean` | 1,276 | `aliasListL`, `aliasListR`, `aliasCandL`, `aliasCandR`, `aliasMatchPairs`, `aliasTrialOut`, `aliasTrialRawWork`, `expected_aliasTrialRawWork_rIdx_le`, `multi_trial_miss_prob_le` |
| `AliasSubsetSum.lean` | 1,182 | `aliasWorkCap_le_exp`, `ssAliasAlg`, `ssAliasWork`, `ssAliasAlg_sound`, `ssAlias_goodPrime_fail_prob_le`, `ssAlias_workCap_fail_prob_le`, `ssAlias_complete_fail_prob_le` |
| `AliasSubsetProduct.lean` | 708 | `spAliasAlg`, `spAliasWork`, `spAliasAlg_sound`, `spAlias_goodPrime_fail_prob_le`, `spAlias_workCap_fail_prob_le`, `spAlias_complete_fail_prob_le` |
| `PrelimSearch.lean` | 513 | `SubsetSumInstance`, `SubsetSumHasSolution`, `SubsetProductInstance`, `SubsetProductHasSolution`, `prelimSubsetSumDP`, `prelimSubsetProductDP`, `additiveDeficiency_transformedWeight_le`, `castChkCoins`, `unifProb_castChkCoins`, `decisionFromEst`, `decisionFromEst_correct` |
| `EndToEndSubsetSum.lean` | 665 | `SubsetSumCoins`, `subsetSumDecider`, `subsetSumWork`, `subsetSumDecider_worstCase_work`, `subsetSumDecider_correct_prob_ge`, `endToEnd_worstCase_subsetSum_048885` |
| `EndToEndSubsetProduct.lean` | 1,097 | `SubsetProductCoins`, `subsetProductDecider`, `subsetProductWork`, `subsetProductDecider_worstCase_work`, `subsetProductDecider_correct_prob_ge`, `endToEnd_worstCase_subsetProduct_048885_noFactoring` |

## Formalization Notes

- **Cost model honesty:** `subsetSumWork` and `subsetProductWork` explicitly charge unit-cost operations (per element, table entry, candidate, match, BSGS step, and final alias cancellation) on an explicit non-negative real counter capped by deterministic hard work-budget cutoffs, rather than a bit-level Turing machine simulator; every phase including preliminary DP, primitive-root search, BSGS discrete logarithms (under standard hash/sorted table lookup `O(sqrt P * log P)`), alias extraction, Fourier checksum estimation, and final subtraction is accounted for.
- **Zero oracle inspection and zero factoring:** Neither `subsetSumDecider` nor `subsetProductDecider` inspects `SubsetSumHasSolution` or `SubsetProductHasSolution`. For Exact Subset Product, `P - 1` (size `< 2^(0.5176 n + 2)`) is factored in `O(sqrt P) = O(2^(0.2588 n))` time for primitive-root verification, while the input integers `a_i` and target `t` are NEVER factored (all exactness checks use rational-cleared `ratVal` / `multDiscrepancy` arithmetic).
- **Standard axioms only:** Every theorem in all 27 modules depends strictly on Lean's standard axioms `[propext, Classical.choice, Quot.sound]` (verified by `Axioms.lean` and `KernelCheck.lean --forbid-new-axioms`).

## Companion Manuscript and Exact Verification Scripts

- **Manuscript (`paper/`):**
  - `paper/2026-12-07_paperB_fourier_lsf_beyond_binary.tex`: standalone LaTeX source for Paper B (*Fourier Locality-Sensitive Filtering Beyond Binary Subset Sum*).
  - `paper/2026-12-07_paperB_fourier_lsf_beyond_binary.pdf`: compiled PDF preprint.
- **Exact Python certifiers and algorithmic verifiers (`scripts/`):**
  - `scripts/certify_s3_qary_exact.py`: exact `fractions.Fraction` and 80-bit dyadic-integer interval certifier for `q`-ary Subset Sum (`q in {3, 4, 5}`), signed Subset Sum, and bounded-sum Equal-Subset-Sum.
  - `scripts/verify_s3_end_to_end_algorithms.py`: end-to-end small-`n` algorithmic verification suite for `q`-ary Fourier-LSF and zero-histogram alias extraction.
  - `scripts/certify_b1_asymmetric_exact.py`: exact `fractions.Fraction` interval-arithmetic certifier for asymmetric (`cos + sin`, degree-12) zero-alias filters (`0.47365 n`, `0.49996 n` at `W <= 2^(0.53075 n)`, `0.38508 n`, `0.29268 n`).
  - `scripts/certify_zero_alias_sub0474.py`: exact `fractions.Fraction` Boxcar-10 (`N = 128`) zero-alias interval certifier (also imported by `verify_cross_pollination_exact.py`).
  - `scripts/verify_b2_ddim_and_b3_subset_product.py`: executable verification suite for `d`-dimensional coordinate-split digit engines and factoring-free Exact Subset Product.
  - `scripts/verify_b4_audit_fixes.py`: executable verification of correlated 0-1 Knapsack NUFFT/MVV fixes, hard-core NO-instances, and Mahler-measure Sanov curves (uses `numpy`).
  - `scripts/verify_d1_derandomization.py`: verification of `O(n log n)`-bit randomness collapse and Shoup-irreducible / Trace-Weil constructions.
  - `scripts/verify_d2_maxss_knapsack.py`: verification of Max-Subset-Sum and correlated Knapsack reductions.
  - `scripts/verify_d3_3way_lsf_and_implicit_alias.py`: verification of 3-way LSF and implicit-alias lower-bound checks.
  - `scripts/verify_cross_pollination_exact.py`: exact `fractions.Fraction` verification of `Cert D2-Slack` (`O_c(2^(0.49925 n))`) and `K = 3` vs `K = 2` comparison.

