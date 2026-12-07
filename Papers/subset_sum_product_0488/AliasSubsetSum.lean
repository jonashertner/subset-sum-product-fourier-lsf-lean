module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.ZMod.Basic
public import Papers.subset_sum_product_0488.AliasCore
public import Papers.subset_sum_product_0488.AliasEngine
public import Papers.subset_sum_product_0488.AliasExtraction
public import Papers.subset_sum_product_0488.BoxcarBlocks
public import Papers.subset_sum_product_0488.BoxcarCertificate
public import Papers.subset_sum_product_0488.Deficiency
public import Papers.subset_sum_product_0488.FiniteProbSpace
public import Papers.subset_sum_product_0488.Isolation
public import Papers.subset_sum_product_0488.PrimeCollisions

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Phase 4C: Global Hard Work Cap & Worst-Case Subset Sum Alias-Extraction Algorithm

Provides:
1. Dyadic prime instances, the unified polynomial discrepancy bit bound `aliasBitBound c n`,
   and the deterministic Phase 4 hard work cap `aliasWorkCap c n` (`<= C_c * 2^{0.488845 n}`).
2. Unified random-prime divisibility (`unifProb_dyadicPrime_dvd_le`, `expected_prime_div_pairs_le`)
   and Sharpened Lemma 5.2 (`prime_good_sparse_fail_prob_le`).
3. Concrete Worst-Case Subset Sum Phase 4 extractor (`ssAliasAlg`, `ssAliasWork`) with full
   soundness, good-prime (`<= 1/192`), work-cap (`<= 1/48`), and completeness (`<= 1/96`) proofs.
-/

public section

namespace Papers.subset_sum_product_0488

open scoped BigOperators

/-! ### Part 1: Dyadic Prime Instances, Bit-Length Bound & Global Hard Work Cap -/

instance instFactPrimeDyadicSub {L : ℕ} (P : {p : ℕ // p ∈ dyadicPrimePool L}) :
    Fact P.1.Prime := ⟨dyadicPrimePool_prime P.2⟩

instance instNeZeroDyadicSub {L : ℕ} (P : {p : ℕ // p ∈ dyadicPrimePool L}) :
    NeZero P.1 := ⟨(dyadicPrimePool_prime P.2).ne_zero⟩

instance instNeZeroDyadicSubOne {n : ℕ} (P : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)}) :
    NeZero (P.1 - 1) :=
  ⟨by have := (dyadicPrimePool_bounds (aliasLp_ge_14 n) P.2).2.2; omega⟩

/-- Polynomial discrepancy bit-length upper bound `B(c, n) = 2 * n * (n^c + 1) + 3 * n + 6`
covering both transformed Subset Sum and rational-cleared Subset Product for all `b <= n^c`. -/
def aliasBitBound (c n : ℕ) : ℕ :=
  2 * n * (n ^ c + 1) + 3 * n + 6

lemma aliasBitBound_def (c n : ℕ) :
    aliasBitBound c n = 2 * n * (n ^ c + 1) + 3 * n + 6 := by rfl

lemma aliasBitBound_le_mul (c : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (aliasBitBound c n : ℝ) ≤ 13 * (n : ℝ) ^ (c + 1) := by
  unfold aliasBitBound
  push_cast
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnc : (1 : ℝ) ≤ (n : ℝ) ^ c := one_le_pow₀ hn1
  have hnc1 : (n : ℝ) ^ (c + 1) = (n : ℝ) ^ c * (n : ℝ) := pow_succ (n : ℝ) c
  have h1_le_nc1 : (1 : ℝ) ≤ (n : ℝ) ^ (c + 1) := one_le_pow₀ hn1
  have hn_le_nc1 : (n : ℝ) ≤ (n : ℝ) ^ (c + 1) := by nlinarith
  nlinarith

/-- Unified expected Phase 4 raw work upper bound (over all `<= 12 * n^2 + 1` targets and `T`
trials). -/
noncomputable def aliasWorkExpBound (c n : ℕ) : ℝ :=
  (12 * (n : ℝ) ^ 2 + 1) * (aliasNumTrials n : ℝ) * (
    aliasTrialBuildListBound n +
    ((aliasS0 n : ℝ) + 1) * ((n : ℝ) + 1) * (2 / (2 : ℝ) ^ aliasLq n) *
      (2 : ℝ) ^ (((n - aliasM n : ℕ) : ℝ) +
        2 * (aliasM n : ℝ) * binEntropy2 ((14 / 37 : ℝ) / 2)) *
      (6 * (aliasBitBound c n : ℝ) * (aliasLp n : ℝ) / (2 : ℝ) ^ aliasLp n))

lemma aliasWorkExpBound_def (c n : ℕ) :
    aliasWorkExpBound c n =
      (12 * (n : ℝ) ^ 2 + 1) * (aliasNumTrials n : ℝ) * (
        aliasTrialBuildListBound n +
        ((aliasS0 n : ℝ) + 1) * ((n : ℝ) + 1) * (2 / (2 : ℝ) ^ aliasLq n) *
          (2 : ℝ) ^ (((n - aliasM n : ℕ) : ℝ) +
            2 * (aliasM n : ℝ) * binEntropy2 ((14 / 37 : ℝ) / 2)) *
          (6 * (aliasBitBound c n : ℝ) * (aliasLp n : ℝ) / (2 : ℝ) ^ aliasLp n)) := by rfl

/-- Deterministic Phase 4 hard work-budget cutoff `48 * aliasWorkExpBound c n`. -/
noncomputable def aliasWorkCap (c n : ℕ) : ℝ :=
  48 * aliasWorkExpBound c n

lemma aliasWorkCap_def (c n : ℕ) :
    aliasWorkCap c n = 48 * aliasWorkExpBound c n := by rfl

lemma aliasWorkExpBound_pos (c n : ℕ) : 0 < aliasWorkExpBound c n := by
  rw [aliasWorkExpBound_def]
  have hT : (0 : ℝ) < (aliasNumTrials n : ℝ) := Nat.cast_pos.mpr (aliasNumTrials_pos n)
  have hLp : (0 : ℝ) < (aliasLp n : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) (aliasLp_ge_14 n))
  have hB : (0 : ℝ) < (aliasBitBound c n : ℝ) := by unfold aliasBitBound; positivity
  have hbl : 0 ≤ aliasTrialBuildListBound n := aliasTrialBuildListBound_nonneg n
  have hsecond : 0 < ((aliasS0 n : ℝ) + 1) * ((n : ℝ) + 1) * (2 / (2 : ℝ) ^ aliasLq n) *
      (2 : ℝ) ^ (((n - aliasM n : ℕ) : ℝ) +
        2 * (aliasM n : ℝ) * binEntropy2 ((14 / 37 : ℝ) / 2)) *
      (6 * (aliasBitBound c n : ℝ) * (aliasLp n : ℝ) / (2 : ℝ) ^ aliasLp n) := by positivity
  have hsum : 0 < aliasTrialBuildListBound n +
      ((aliasS0 n : ℝ) + 1) * ((n : ℝ) + 1) * (2 / (2 : ℝ) ^ aliasLq n) *
        (2 : ℝ) ^ (((n - aliasM n : ℕ) : ℝ) +
          2 * (aliasM n : ℝ) * binEntropy2 ((14 / 37 : ℝ) / 2)) *
        (6 * (aliasBitBound c n : ℝ) * (aliasLp n : ℝ) / (2 : ℝ) ^ aliasLp n) := by linarith
  exact mul_pos (mul_pos (by positivity) hT) hsum

lemma aliasWorkCap_pos (c n : ℕ) : 0 < aliasWorkCap c n :=
  mul_pos (by norm_num) (aliasWorkExpBound_pos c n)

lemma aliasWorkCap_nonneg (c n : ℕ) : 0 ≤ aliasWorkCap c n :=
  (aliasWorkCap_pos c n).le

private lemma alias_exp_term1_le {n : ℕ} (hn : 500 ≤ n) :
    (2 : ℝ) ^ ((43112 / 1000000 : ℝ) * (aliasM n : ℝ)) *
      (2 : ℝ) ^ ((n : ℝ) / 4 + (aliasM n : ℝ)) ≤
      (2 : ℝ) ^ ((48883 / 100000 : ℝ) * (n : ℝ)) := by
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have hcert := certB_exponents_certified.2.2.2.2.2.2.2.2.2.1
  have hm := (aliasM_bounds n).2
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have _ : 500 ≤ n := hn
  nlinarith

private lemma alias_exp_term2_le {n : ℕ} (hn : 500 ≤ n) :
    (2 : ℝ) ^ ((43112 / 1000000 : ℝ) * (aliasM n : ℝ)) *
      (2 : ℝ) ^ ((((n - aliasM n : ℕ) : ℝ) / 2) +
        (aliasM n : ℝ) * binEntropy2 ((14 / 37 : ℝ) / 2) - (aliasLq n : ℝ)) ≤
      4 * (2 : ℝ) ^ ((48883 / 100000 : ℝ) * (n : ℝ)) := by
  have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
  rw [h4, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have hcert := certB_exponents_certified.2.2.2.2.2.2.1
  have hcert' : (1 / 2 : ℝ) +
      (binEntropy2 ((14 / 37 : ℝ) / 2) - 1 / 2 - 36985 / 100000 + 43112 / 1000000) *
        (8802 / 100000) < 48883 / 100000 := by
    rw [binEntropy2_def]; exact hcert
  have hcoef_le : binEntropy2 ((14 / 37 : ℝ) / 2) - 1 / 2 - 36985 / 100000 +
      43112 / 1000000 ≤ 1 := by
    have h1 : binEntropy2 ((14 / 37 : ℝ) / 2) ≤ 1 := by
      rw [binEntropy2_def, div_le_one (Real.log_pos (by norm_num))]
      exact Real.binEntropy_le_log_two
    linarith
  have hcoef_ge : -1 ≤ binEntropy2 ((14 / 37 : ℝ) / 2) - 1 / 2 - 36985 / 100000 +
      43112 / 1000000 := by
    have h0 : 0 ≤ binEntropy2 ((14 / 37 : ℝ) / 2) := by
      rw [binEntropy2_def]
      exact div_nonneg (Real.binEntropy_nonneg (by norm_num) (by norm_num))
        (Real.log_pos (by norm_num)).le
    linarith
  have hm := aliasM_bounds n
  have hLq := (aliasLq_bounds hn).1
  have hmn : aliasM n ≤ n := by have := aliasM_le_half n; omega
  have hsub : ((n - aliasM n : ℕ) : ℝ) = (n : ℝ) - (aliasM n : ℝ) := Nat.cast_sub hmn
  rw [hsub]
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  set α : ℝ := binEntropy2 ((14 / 37 : ℝ) / 2) - 1 / 2 - 36985 / 100000 + 43112 / 1000000
  have hα_mul : α * (aliasM n : ℝ) ≤ α * ((8802 / 100000 : ℝ) * (n : ℝ)) + 1 := by
    by_cases hα : 0 ≤ α
    · nlinarith [hm.2]
    · nlinarith [hm.1]
  have hexp_eq : (43112 / 1000000 : ℝ) * (aliasM n : ℝ) +
      (((n : ℝ) - (aliasM n : ℝ)) / 2 + (aliasM n : ℝ) * binEntropy2 ((14 / 37 : ℝ) / 2) -
        (aliasLq n : ℝ)) =
      (n : ℝ) / 2 + α * (aliasM n : ℝ) +
        ((36985 / 100000 : ℝ) * (aliasM n : ℝ) - (aliasLq n : ℝ)) := by
    dsimp only [α]; ring
  rw [hexp_eq]
  nlinarith

private lemma alias_exp_term3_le {n : ℕ} (hn : 500 ≤ n) :
    (2 : ℝ) ^ ((43112 / 1000000 : ℝ) * (aliasM n : ℝ)) *
      ((2 : ℝ) ^ (((n - aliasM n : ℕ) : ℝ) +
        2 * (aliasM n : ℝ) * binEntropy2 ((14 / 37 : ℝ) / 2)) /
        ((2 : ℝ) ^ aliasLq n * (2 : ℝ) ^ aliasLp n)) ≤
      16 * (2 : ℝ) ^ ((48883 / 100000 : ℝ) * (n : ℝ)) := by
  have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
  have hdiv : (2 : ℝ) ^ (((n - aliasM n : ℕ) : ℝ) +
        2 * (aliasM n : ℝ) * binEntropy2 ((14 / 37 : ℝ) / 2)) /
        ((2 : ℝ) ^ aliasLq n * (2 : ℝ) ^ aliasLp n) =
      (2 : ℝ) ^ ((((n - aliasM n : ℕ) : ℝ) +
        2 * (aliasM n : ℝ) * binEntropy2 ((14 / 37 : ℝ) / 2)) -
        ((aliasLq n : ℝ) + (aliasLp n : ℝ))) := by
    rw [← Real.rpow_natCast (2 : ℝ) (aliasLq n), ← Real.rpow_natCast (2 : ℝ) (aliasLp n),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
  rw [hdiv, h16, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have hcert := certB_exponents_certified.2.2.2.2.2.2.2.1
  have hcert' : (1 : ℝ) +
      (2 * binEntropy2 ((14 / 37 : ℝ) / 2) - 1 - 36985 / 100000 + 43112 / 1000000) *
        (8802 / 100000) - 51759 / 100000 + 1 / 100000 < 48883 / 100000 := by
    rw [binEntropy2_def]; exact hcert
  have hcoef_le : 2 * binEntropy2 ((14 / 37 : ℝ) / 2) - 1 - 36985 / 100000 +
      43112 / 1000000 ≤ 2 := by
    have h1 : binEntropy2 ((14 / 37 : ℝ) / 2) ≤ 1 := by
      rw [binEntropy2_def, div_le_one (Real.log_pos (by norm_num))]
      exact Real.binEntropy_le_log_two
    linarith
  have hcoef_ge : -2 ≤ 2 * binEntropy2 ((14 / 37 : ℝ) / 2) - 1 - 36985 / 100000 +
      43112 / 1000000 := by
    have h0 : 0 ≤ binEntropy2 ((14 / 37 : ℝ) / 2) := by
      rw [binEntropy2_def]
      exact div_nonneg (Real.binEntropy_nonneg (by norm_num) (by norm_num))
        (Real.log_pos (by norm_num)).le
    linarith
  have hm := aliasM_bounds n
  have hLq := (aliasLq_bounds hn).1
  have hLp := (aliasLp_bounds (by omega : 40 ≤ n)).1
  have hmn : aliasM n ≤ n := by have := aliasM_le_half n; omega
  have hsub : ((n - aliasM n : ℕ) : ℝ) = (n : ℝ) - (aliasM n : ℝ) := Nat.cast_sub hmn
  rw [hsub]
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  set β : ℝ := 2 * binEntropy2 ((14 / 37 : ℝ) / 2) - 1 - 36985 / 100000 + 43112 / 1000000
  have hβ_mul : β * (aliasM n : ℝ) ≤ β * ((8802 / 100000 : ℝ) * (n : ℝ)) + 2 := by
    by_cases hβ : 0 ≤ β
    · nlinarith [hm.2]
    · nlinarith [hm.1]
  have hexp_eq : (43112 / 1000000 : ℝ) * (aliasM n : ℝ) +
      ((n : ℝ) - (aliasM n : ℝ) + 2 * (aliasM n : ℝ) * binEntropy2 ((14 / 37 : ℝ) / 2) -
        ((aliasLq n : ℝ) + (aliasLp n : ℝ))) =
      (n : ℝ) + β * (aliasM n : ℝ) - (51759 / 100000 : ℝ) * (n : ℝ) +
        ((36985 / 100000 : ℝ) * (aliasM n : ℝ) - (aliasLq n : ℝ)) +
        ((51759 / 100000 : ℝ) * (n : ℝ) - (aliasLp n : ℝ)) := by
    dsimp only [β]; ring
  rw [hexp_eq]
  nlinarith

/-- **Global Hard Work Cap Exponential Bound (`aliasWorkCap_le_exp`):**
For every polynomial degree `c : ℕ`, there exists `C_c > 0` such that for all `n >= 500`,
`aliasWorkCap c n <= C_c * 2^{(488845 / 1000000) * n}`. -/
theorem aliasWorkCap_le_exp (c : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 500 ≤ n →
      aliasWorkCap c n ≤ C * (2 : ℝ) ^ ((488845 / 1000000 : ℝ) * (n : ℝ)) := by
  obtain ⟨Cp, hCp, hpow⟩ := pow_le_const_mul_two_rpow (c + 10)
    (by norm_num : (0 : ℝ) < 15 / 1000000)
  refine ⟨48 * 13 * 13000 * 16 * 22 * 4 * (156 * 16 * 13) * Cp, by positivity, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have h12n2 : 12 * (n : ℝ) ^ 2 + 1 ≤ 13 * (n : ℝ) ^ 2 := by nlinarith
  have hn1_le : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
  have h2n20 : 2 * (n : ℝ) + 20 ≤ 22 * (n : ℝ) := by linarith
  have hs0_le : (aliasS0 n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
    linarith [(aliasS0_bounds n).2, (aliasM_bounds n).2]
  have hn40_R : (40 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 40 ≤ n by omega)
  have hLp_le : (aliasLp n : ℝ) ≤ (n : ℝ) := by
    linarith [(aliasLp_bounds (by omega : 40 ≤ n)).2]
  have hB_le : (aliasBitBound c n : ℝ) ≤ 13 * (n : ℝ) ^ (c + 1) :=
    aliasBitBound_le_mul c (by omega)
  have hT_le : (aliasNumTrials n : ℝ) ≤
      13000 * 8 * 22 * (n : ℝ) ^ 4 *
        (2 : ℝ) ^ ((43112 / 1000000 : ℝ) * (aliasM n : ℝ)) := by
    refine (aliasNumTrials_le n).trans ?_
    have hcube : ((n : ℝ) + 1) ^ 3 ≤ 8 * (n : ℝ) ^ 3 := by nlinarith [sq_nonneg ((n : ℝ) - 1)]
    calc
      13000 * ((n : ℝ) + 1) ^ 3 * (2 * (n : ℝ) + 20) *
          (2 : ℝ) ^ ((43112 / 1000000 : ℝ) * (aliasM n : ℝ))
          ≤ 13000 * (8 * (n : ℝ) ^ 3) * (22 * (n : ℝ)) *
            (2 : ℝ) ^ ((43112 / 1000000 : ℝ) * (aliasM n : ℝ)) := by gcongr
      _ = 13000 * 8 * 22 * (n : ℝ) ^ 4 *
            (2 : ℝ) ^ ((43112 / 1000000 : ℝ) * (aliasM n : ℝ)) := by ring
  have hinner_le :
      (2 : ℝ) ^ ((43112 / 1000000 : ℝ) * (aliasM n : ℝ)) * (
        aliasTrialBuildListBound n +
        ((aliasS0 n : ℝ) + 1) * ((n : ℝ) + 1) * (2 / (2 : ℝ) ^ aliasLq n) *
          (2 : ℝ) ^ (((n - aliasM n : ℕ) : ℝ) +
            2 * (aliasM n : ℝ) * binEntropy2 ((14 / 37 : ℝ) / 2)) *
          (6 * (aliasBitBound c n : ℝ) * (aliasLp n : ℝ) / (2 : ℝ) ^ aliasLp n)) ≤
      4 * (156 * 16 * 13) * (n : ℝ) ^ (c + 4) *
        (2 : ℝ) ^ ((48883 / 100000 : ℝ) * (n : ℝ)) := by
    have ht1 := alias_exp_term1_le hn
    have ht2 := alias_exp_term2_le hn
    have ht3 := alias_exp_term3_le hn
    have hprod_sn : ((aliasS0 n : ℝ) + 1) * ((n : ℝ) + 1) ≤ 4 * (n : ℝ) ^ 2 := by nlinarith
    have hnc_ge : (1 : ℝ) ≤ (n : ℝ) ^ (c + 2) := one_le_pow₀ hn1
    have hpow_c4 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ (c + 4) := by
      have : (n : ℝ) ^ (c + 4) = (n : ℝ) ^ 2 * (n : ℝ) ^ (c + 2) := by
        rw [← pow_add]; congr 1; omega
      nlinarith [sq_nonneg (n : ℝ)]
    have hB_Lp : 6 * (aliasBitBound c n : ℝ) * (aliasLp n : ℝ) ≤ 78 * (n : ℝ) ^ (c + 2) := by
      have h1 : (aliasBitBound c n : ℝ) * (aliasLp n : ℝ) ≤
          (13 * (n : ℝ) ^ (c + 1)) * (n : ℝ) :=
        mul_le_mul hB_le hLp_le (Nat.cast_nonneg _) (by positivity)
      have h2 : (n : ℝ) ^ (c + 1) * (n : ℝ) = (n : ℝ) ^ (c + 2) := (pow_succ (n : ℝ) (c + 1)).symm
      linarith
    have hpart1 : (2 : ℝ) ^ ((43112 / 1000000 : ℝ) * (aliasM n : ℝ)) *
        aliasTrialBuildListBound n ≤
        (4 * (n : ℝ) ^ 2) * (54 * (2 : ℝ) ^ ((48883 / 100000 : ℝ) * (n : ℝ))) := by
      rw [aliasTrialBuildListBound_def]
      have hrew : (2 : ℝ) ^ ((43112 / 1000000 : ℝ) * (aliasM n : ℝ)) *
          (((aliasS0 n : ℝ) + 1) * ((n : ℝ) + 1) * (
            6 * (2 : ℝ) ^ ((n : ℝ) / 4 + (aliasM n : ℝ)) +
            12 * (2 : ℝ) ^ ((((n - aliasM n : ℕ) : ℝ) / 2) +
              (aliasM n : ℝ) * binEntropy2 ((14 / 37 : ℝ) / 2) - (aliasLq n : ℝ)))) =
          (((aliasS0 n : ℝ) + 1) * ((n : ℝ) + 1)) * (
            6 * ((2 : ℝ) ^ ((43112 / 1000000 : ℝ) * (aliasM n : ℝ)) *
              (2 : ℝ) ^ ((n : ℝ) / 4 + (aliasM n : ℝ))) +
            12 * ((2 : ℝ) ^ ((43112 / 1000000 : ℝ) * (aliasM n : ℝ)) *
              (2 : ℝ) ^ ((((n - aliasM n : ℕ) : ℝ) / 2) +
                (aliasM n : ℝ) * binEntropy2 ((14 / 37 : ℝ) / 2) - (aliasLq n : ℝ)))) := by ring
      rw [hrew]
      refine mul_le_mul hprod_sn (by linarith) (by positivity) (by positivity)
    have hpart2 : (2 : ℝ) ^ ((43112 / 1000000 : ℝ) * (aliasM n : ℝ)) * (
          ((aliasS0 n : ℝ) + 1) * ((n : ℝ) + 1) * (2 / (2 : ℝ) ^ aliasLq n) *
          (2 : ℝ) ^ (((n - aliasM n : ℕ) : ℝ) +
            2 * (aliasM n : ℝ) * binEntropy2 ((14 / 37 : ℝ) / 2)) *
          (6 * (aliasBitBound c n : ℝ) * (aliasLp n : ℝ) / (2 : ℝ) ^ aliasLp n)) ≤
        (4 * (n : ℝ) ^ 2) * (156 * (n : ℝ) ^ (c + 2)) *
          (16 * (2 : ℝ) ^ ((48883 / 100000 : ℝ) * (n : ℝ))) := by
      have hrew : (2 : ℝ) ^ ((43112 / 1000000 : ℝ) * (aliasM n : ℝ)) * (
            ((aliasS0 n : ℝ) + 1) * ((n : ℝ) + 1) * (2 / (2 : ℝ) ^ aliasLq n) *
            (2 : ℝ) ^ (((n - aliasM n : ℕ) : ℝ) +
              2 * (aliasM n : ℝ) * binEntropy2 ((14 / 37 : ℝ) / 2)) *
            (6 * (aliasBitBound c n : ℝ) * (aliasLp n : ℝ) / (2 : ℝ) ^ aliasLp n)) =
          (((aliasS0 n : ℝ) + 1) * ((n : ℝ) + 1)) *
            (2 * (6 * (aliasBitBound c n : ℝ) * (aliasLp n : ℝ))) *
            ((2 : ℝ) ^ ((43112 / 1000000 : ℝ) * (aliasM n : ℝ)) *
              ((2 : ℝ) ^ (((n - aliasM n : ℕ) : ℝ) +
                2 * (aliasM n : ℝ) * binEntropy2 ((14 / 37 : ℝ) / 2)) /
                ((2 : ℝ) ^ aliasLq n * (2 : ℝ) ^ aliasLp n))) := by ring
      rw [hrew]
      refine mul_le_mul (mul_le_mul hprod_sn (by linarith) (by positivity) (by positivity))
        ht3 (by positivity) (by positivity)
    rw [mul_add]
    have hpow_comb : (n : ℝ) ^ 2 * (n : ℝ) ^ (c + 2) = (n : ℝ) ^ (c + 4) := by
      rw [← pow_add]; congr 1; omega
    have hpos_tau : (0 : ℝ) ≤ (2 : ℝ) ^ ((48883 / 100000 : ℝ) * (n : ℝ)) :=
      Real.rpow_nonneg (by norm_num) _
    have hp1' : (4 * (n : ℝ) ^ 2) * (54 * (2 : ℝ) ^ ((48883 / 100000 : ℝ) * (n : ℝ))) ≤
        216 * (n : ℝ) ^ (c + 4) * (2 : ℝ) ^ ((48883 / 100000 : ℝ) * (n : ℝ)) := by
      have h := mul_le_mul_of_nonneg_right hpow_c4 hpos_tau
      linarith
    have hp2' : (4 * (n : ℝ) ^ 2) * (156 * (n : ℝ) ^ (c + 2)) *
        (16 * (2 : ℝ) ^ ((48883 / 100000 : ℝ) * (n : ℝ))) =
        4 * 156 * 16 * (n : ℝ) ^ (c + 4) * (2 : ℝ) ^ ((48883 / 100000 : ℝ) * (n : ℝ)) := by
      rw [← hpow_comb]; ring
    have hnn_term : (0 : ℝ) ≤ (n : ℝ) ^ (c + 4) * (2 : ℝ) ^ ((48883 / 100000 : ℝ) * (n : ℝ)) := by
      positivity
    linarith
  have hcap_le : aliasWorkCap c n ≤
      48 * 13 * 13000 * 16 * 22 * 4 * (156 * 16 * 13) * (n : ℝ) ^ (c + 10) *
        (2 : ℝ) ^ ((48883 / 100000 : ℝ) * (n : ℝ)) := by
    rw [aliasWorkCap_def, aliasWorkExpBound_def]
    set inner := aliasTrialBuildListBound n +
      ((aliasS0 n : ℝ) + 1) * ((n : ℝ) + 1) * (2 / (2 : ℝ) ^ aliasLq n) *
        (2 : ℝ) ^ (((n - aliasM n : ℕ) : ℝ) +
          2 * (aliasM n : ℝ) * binEntropy2 ((14 / 37 : ℝ) / 2)) *
        (6 * (aliasBitBound c n : ℝ) * (aliasLp n : ℝ) / (2 : ℝ) ^ aliasLp n)
    have hinner_nn : 0 ≤ inner := by
      dsimp only [inner]; exact add_nonneg (aliasTrialBuildListBound_nonneg n) (by positivity)
    have h1 : 48 * ((12 * (n : ℝ) ^ 2 + 1) * (aliasNumTrials n : ℝ) * inner) ≤
        48 * ((13 * (n : ℝ) ^ 2) *
          (13000 * 8 * 22 * (n : ℝ) ^ 4 *
            (2 : ℝ) ^ ((43112 / 1000000 : ℝ) * (aliasM n : ℝ))) * inner) := by gcongr
    have h2 : 48 * ((13 * (n : ℝ) ^ 2) *
          (13000 * 8 * 22 * (n : ℝ) ^ 4 *
            (2 : ℝ) ^ ((43112 / 1000000 : ℝ) * (aliasM n : ℝ))) * inner) =
        (48 * 13 * 13000 * 8 * 22 * (n : ℝ) ^ 6) *
          ((2 : ℝ) ^ ((43112 / 1000000 : ℝ) * (aliasM n : ℝ)) * inner) := by ring
    have h3 : (48 * 13 * 13000 * 8 * 22 * (n : ℝ) ^ 6) *
          ((2 : ℝ) ^ ((43112 / 1000000 : ℝ) * (aliasM n : ℝ)) * inner) ≤
        (48 * 13 * 13000 * 8 * 22 * (n : ℝ) ^ 6) *
          (4 * (156 * 16 * 13) * (n : ℝ) ^ (c + 4) *
            (2 : ℝ) ^ ((48883 / 100000 : ℝ) * (n : ℝ))) :=
      mul_le_mul_of_nonneg_left hinner_le (by positivity)
    have hpow10 : (n : ℝ) ^ 6 * (n : ℝ) ^ (c + 4) = (n : ℝ) ^ (c + 10) := by
      rw [← pow_add]; congr 1; omega
    have hnn10 : (0 : ℝ) ≤ (n : ℝ) ^ (c + 10) * (2 : ℝ) ^ ((48883 / 100000 : ℝ) * (n : ℝ)) := by
      positivity
    have h4 : (48 * 13 * 13000 * 8 * 22 * (n : ℝ) ^ 6) *
          (4 * (156 * 16 * 13) * (n : ℝ) ^ (c + 4) *
            (2 : ℝ) ^ ((48883 / 100000 : ℝ) * (n : ℝ))) ≤
        48 * 13 * 13000 * 16 * 22 * 4 * (156 * 16 * 13) * (n : ℝ) ^ (c + 10) *
          (2 : ℝ) ^ ((48883 / 100000 : ℝ) * (n : ℝ)) := by
      have heq : (48 * 13 * 13000 * 8 * 22 * (n : ℝ) ^ 6) *
          (4 * (156 * 16 * 13) * (n : ℝ) ^ (c + 4) *
            (2 : ℝ) ^ ((48883 / 100000 : ℝ) * (n : ℝ))) =
          48 * 13 * 13000 * 8 * 22 * 4 * (156 * 16 * 13) *
            ((n : ℝ) ^ (c + 10) * (2 : ℝ) ^ ((48883 / 100000 : ℝ) * (n : ℝ))) := by
        rw [← hpow10]; ring
      rw [heq]; linarith
    exact h1.trans (h2.le.trans (h3.trans h4))
  refine hcap_le.trans ?_
  have hpow_n := hpow n
  have hexp_add : (2 : ℝ) ^ ((15 / 1000000 : ℝ) * (n : ℝ)) *
      (2 : ℝ) ^ ((48883 / 100000 : ℝ) * (n : ℝ)) =
      (2 : ℝ) ^ ((488845 / 1000000 : ℝ) * (n : ℝ)) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  calc
    48 * 13 * 13000 * 16 * 22 * 4 * (156 * 16 * 13) * (n : ℝ) ^ (c + 10) *
        (2 : ℝ) ^ ((48883 / 100000 : ℝ) * (n : ℝ))
        ≤ 48 * 13 * 13000 * 16 * 22 * 4 * (156 * 16 * 13) *
          (Cp * (2 : ℝ) ^ ((15 / 1000000 : ℝ) * (n : ℝ))) *
          (2 : ℝ) ^ ((48883 / 100000 : ℝ) * (n : ℝ)) := by gcongr
    _ = 48 * 13 * 13000 * 16 * 22 * 4 * (156 * 16 * 13) * Cp *
          ((2 : ℝ) ^ ((15 / 1000000 : ℝ) * (n : ℝ)) *
            (2 : ℝ) ^ ((48883 / 100000 : ℝ) * (n : ℝ))) := by ring
    _ = _ := by rw [hexp_add]

/-! ### Part 2: Unified Prime-Divisibility & Sharpened Lemma 5.2 Helpers -/

/-- Exact probability that a uniform dyadic prime `P ∈ dyadicPrimePool L` (`14 <= L`) divides
a nonzero integer `D` with `D.natAbs < 2 ^ B`. -/
lemma unifProb_dyadicPrime_dvd_le {L B : ℕ} (hL : 14 ≤ L) {D : ℤ}
    (hD : D ≠ 0) (hB : D.natAbs < 2 ^ B) :
    unifProb (fun P : {p : ℕ // p ∈ dyadicPrimePool L} => (P.1 : ℤ) ∣ D) ≤
      6 * (B : ℝ) * (L : ℝ) / (2 : ℝ) ^ L := by
  classical
  have hcoll := random_prime_collision_bound hL hD hB
  rw [unifProb_eq_card_div, Fintype.card_coe, dyadicPrimePool_eq hL]
  have hfilt : (Finset.univ.filter fun P : {p : ℕ // p ∈ primesInDyadic L} =>
      (P.1 : ℤ) ∣ D).card =
      ((primesInDyadic L).filter fun p : ℕ => (p : ℤ) ∣ D).card := by
    refine Finset.card_bij (fun P _ => P.1) ?_ ?_ ?_
    · intro P hP; exact Finset.mem_filter.mpr ⟨P.2, (Finset.mem_filter.mp hP).2⟩
    · intro P₁ _ P₂ _ heq; exact Subtype.ext heq
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpD, hdvd⟩
      exact ⟨⟨p, hpD⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdvd⟩, rfl⟩
  refine le_trans (le_of_eq ?_) hcoll
  congr 1; exact_mod_cast hfilt

/-- Unified prime-averaged collision bound for any `P`-independent discrepancy function `D_fn`. -/
lemma expected_prime_div_pairs_le {α : Type*} {L B : ℕ} (hL : 14 ≤ L)
    (Pairs : Finset α) (D_fn : α → ℤ)
    (hB : ∀ p ∈ Pairs, D_fn p ≠ 0 → (D_fn p).natAbs < 2 ^ B) :
    unifAvg (fun P : {p : ℕ // p ∈ dyadicPrimePool L} =>
        ((Pairs.filter fun p => D_fn p ≠ 0 ∧ (P.1 : ℤ) ∣ D_fn p).card : ℝ)) ≤
      (Pairs.card : ℝ) * (6 * (B : ℝ) * (L : ℝ) / (2 : ℝ) ^ L) := by
  classical
  have hrew : (fun P : {p : ℕ // p ∈ dyadicPrimePool L} =>
      ((Pairs.filter fun p => D_fn p ≠ 0 ∧ (P.1 : ℤ) ∣ D_fn p).card : ℝ)) =
      fun P => ∑ p ∈ Pairs, if D_fn p ≠ 0 ∧ (P.1 : ℤ) ∣ D_fn p then (1 : ℝ) else 0 :=
    funext fun P => by
      rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun _ _ => by simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [hrew, unifAvg_sum]
  have hterm : ∀ p ∈ Pairs,
      unifAvg (fun P : {p : ℕ // p ∈ dyadicPrimePool L} =>
        if D_fn p ≠ 0 ∧ (P.1 : ℤ) ∣ D_fn p then (1 : ℝ) else 0) ≤
      6 * (B : ℝ) * (L : ℝ) / (2 : ℝ) ^ L := fun p hp => by
    rw [← unifProb_eq_unifAvg]
    by_cases hne : D_fn p = 0
    · have hz : unifProb (fun P : {p : ℕ // p ∈ dyadicPrimePool L} =>
          D_fn p ≠ 0 ∧ (P.1 : ℤ) ∣ D_fn p) = 0 :=
        (unifProb_congr fun _ => ⟨fun h => absurd hne h.1, False.elim⟩).trans unifProb_false
      rw [hz]; positivity
    · exact (unifProb_mono fun _ h => h.2).trans (unifProb_dyadicPrime_dvd_le hL hne (hB p hp hne))
  exact (Finset.sum_le_sum hterm).trans (by rw [Finset.sum_const, nsmul_eq_mul])

/-- Unified Sharpened Lemma 5.2 failure bound (`<= 1 / 384`) for any discrepancy function on
`sparsePairs n (aliasS0 n)` bounded by `2 ^ aliasBitBound c n`. -/
theorem prime_good_sparse_fail_prob_le (c : ℕ) :
    ∃ n₀ : ℕ, 40 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      ∀ disc : Finset (Fin n) × Finset (Fin n) → ℤ,
        (∀ v ∈ sparsePairs n (aliasS0 n), disc v ≠ 0 →
          (disc v).natAbs < 2 ^ aliasBitBound c n) →
        unifProb (fun P : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)} =>
          ∃ v ∈ sparsePairs n (aliasS0 n), disc v ≠ 0 ∧ (P.1 : ℤ) ∣ disc v) ≤ 1 / 384 := by
  obtain ⟨n₁, hn₁⟩ := poly_mul_neg_two_rpow_eventually_le
    (312 : ℝ) (c + 3) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 100000)
    (by norm_num : (0 : ℝ) < 1 / 384)
  refine ⟨max 40 n₁, le_max_left _ _, fun n hn disc hB => ?_⟩
  classical
  have hn40 : 40 ≤ n := le_trans (le_max_left _ _) hn
  have hn_n1 : n₁ ≤ n := le_trans (le_max_right _ _) hn
  have hLp14 : 14 ≤ aliasLp n := aliasLp_ge_14 n
  have hshar := sharpened_lemma_5_2 (by omega : 0 < n) (two_mul_aliasS0_le_n n) hLp14 disc hB
  rw [unifProb_eq_card_div, Fintype.card_coe, dyadicPrimePool_eq hLp14]
  have hfilt : (Finset.univ.filter fun P : {p : ℕ // p ∈ primesInDyadic (aliasLp n)} =>
      ∃ v ∈ sparsePairs n (aliasS0 n), disc v ≠ 0 ∧ (P.1 : ℤ) ∣ disc v).card =
      ((primesInDyadic (aliasLp n)).filter fun p : ℕ =>
        ∃ v ∈ sparsePairs n (aliasS0 n), disc v ≠ 0 ∧ (p : ℤ) ∣ disc v).card := by
    refine Finset.card_bij (fun P _ => P.1) ?_ ?_ ?_
    · intro P hP; exact Finset.mem_filter.mpr ⟨P.2, (Finset.mem_filter.mp hP).2⟩
    · intro P₁ _ P₂ _ heq; exact Subtype.ext heq
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpD, hex⟩
      exact ⟨⟨p, hpD⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex⟩, rfl⟩
  have hprob_le : (((Finset.univ.filter fun P : {p : ℕ // p ∈ primesInDyadic (aliasLp n)} =>
      ∃ v ∈ sparsePairs n (aliasS0 n), disc v ≠ 0 ∧ (P.1 : ℤ) ∣ disc v).card : ℝ) /
      ((primesInDyadic (aliasLp n)).card : ℝ)) ≤
      ((aliasS0 n : ℝ) + 1) *
        (2 : ℝ) ^ ((binEntropy2 ((aliasS0 n : ℝ) / (n : ℝ)) + (aliasS0 n : ℝ) / (n : ℝ)) *
          (n : ℝ)) *
        ((6 : ℝ) * (aliasBitBound c n : ℝ) * (aliasLp n : ℝ) / (2 : ℝ) ^ aliasLp n) := by
    refine le_trans (le_of_eq ?_) hshar
    congr 1; exact_mod_cast hfilt
  refine hprob_le.trans ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hs0_div : (aliasS0 n : ℝ) / (n : ℝ) ≤ (14 / 37 : ℝ) * (8802 / 100000) := by
    rw [div_le_iff₀ hn_pos]
    have h1 := (aliasS0_bounds n).2
    have h2 := (aliasM_bounds n).2
    nlinarith
  have hent_le : binEntropy2 ((aliasS0 n : ℝ) / (n : ℝ)) ≤
      binEntropy2 ((14 / 37 : ℝ) * (8802 / 100000)) :=
    binEntropy2_mono_le_half (by positivity) hs0_div (by norm_num)
  have hcert := certB_exponents_certified.2.2.2.2.2.2.2.2.1
  have hcert' : binEntropy2 ((14 / 37 : ℝ) * (8802 / 100000)) +
      (14 / 37 : ℝ) * (8802 / 100000) + 1 / 100000 < 51759 / 100000 := by
    rw [binEntropy2_def]; exact hcert
  have hLp_b := aliasLp_bounds hn40
  have h2Lp : (2 : ℝ) ^ (-(aliasLp n : ℝ)) ≤ 2 * (2 : ℝ) ^ (-(51759 / 100000 : ℝ) * (n : ℝ)) := by
    have h2 : (2 : ℝ) * (2 : ℝ) ^ (-(51759 / 100000 : ℝ) * (n : ℝ)) =
        (2 : ℝ) ^ (1 + -(51759 / 100000 : ℝ) * (n : ℝ)) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    rw [h2]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hLp_b.1])
  have hB_le : (aliasBitBound c n : ℝ) ≤ 13 * (n : ℝ) ^ (c + 1) :=
    aliasBitBound_le_mul c (by omega)
  have hn40_R : (40 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn40
  have hs0_le : (aliasS0 n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
    linarith [(aliasS0_bounds n).2, (aliasM_bounds n).2]
  have hLp_le : (aliasLp n : ℝ) ≤ (n : ℝ) := by linarith [hLp_b.2]
  have hpow_comb : (2 : ℝ) ^ ((binEntropy2 ((aliasS0 n : ℝ) / (n : ℝ)) +
        (aliasS0 n : ℝ) / (n : ℝ)) * (n : ℝ)) / (2 : ℝ) ^ aliasLp n ≤
      2 * (2 : ℝ) ^ (-(1 / 100000 : ℝ) * (n : ℝ)) := by
    rw [← Real.rpow_natCast (2 : ℝ) (aliasLp n), div_eq_mul_inv,
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      (2 : ℝ) ^ ((binEntropy2 ((aliasS0 n : ℝ) / (n : ℝ)) + (aliasS0 n : ℝ) / (n : ℝ)) * (n : ℝ)) *
          (2 : ℝ) ^ (-(aliasLp n : ℝ))
          ≤ (2 : ℝ) ^ ((binEntropy2 ((14 / 37 : ℝ) * (8802 / 100000)) +
              (14 / 37 : ℝ) * (8802 / 100000)) * (n : ℝ)) *
            (2 * (2 : ℝ) ^ (-(51759 / 100000 : ℝ) * (n : ℝ))) := by
              refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) h2Lp
                (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by norm_num) _)
              nlinarith
      _ = 2 * (2 : ℝ) ^ ((binEntropy2 ((14 / 37 : ℝ) * (8802 / 100000)) +
              (14 / 37 : ℝ) * (8802 / 100000) - 51759 / 100000) * (n : ℝ)) := by
              rw [← mul_assoc, mul_comm _ (2 : ℝ), mul_assoc,
                ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
              congr 2; ring
      _ ≤ 2 * (2 : ℝ) ^ (-(1 / 100000 : ℝ) * (n : ℝ)) := by
              refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
                (by norm_num)
              nlinarith
  have hpoly : ((aliasS0 n : ℝ) + 1) * (6 * (aliasBitBound c n : ℝ) * (aliasLp n : ℝ)) ≤
      156 * (n : ℝ) ^ (c + 3) := by
    have h1 : (aliasBitBound c n : ℝ) * (aliasLp n : ℝ) ≤ 13 * (n : ℝ) ^ (c + 2) := by
      have h := mul_le_mul hB_le hLp_le (Nat.cast_nonneg _) (by positivity)
      have hp : (n : ℝ) ^ (c + 1) * (n : ℝ) = (n : ℝ) ^ (c + 2) := (pow_succ _ _).symm
      linarith
    have h2 : ((aliasS0 n : ℝ) + 1) * (6 * ((aliasBitBound c n : ℝ) * (aliasLp n : ℝ))) ≤
        (2 * (n : ℝ)) * (6 * (13 * (n : ℝ) ^ (c + 2))) :=
      mul_le_mul hs0_le (by linarith) (by positivity) (by positivity)
    have hp3 : (n : ℝ) * (n : ℝ) ^ (c + 2) = (n : ℝ) ^ (c + 3) := by ring
    linarith [show (2 * (n : ℝ)) * (6 * (13 * (n : ℝ) ^ (c + 2))) = 156 * (n : ℝ) ^ (c + 3) by
      rw [← hp3]; ring]
  calc
    ((aliasS0 n : ℝ) + 1) *
        (2 : ℝ) ^ ((binEntropy2 ((aliasS0 n : ℝ) / (n : ℝ)) + (aliasS0 n : ℝ) / (n : ℝ)) *
          (n : ℝ)) *
        ((6 : ℝ) * (aliasBitBound c n : ℝ) * (aliasLp n : ℝ) / (2 : ℝ) ^ aliasLp n)
        = (((aliasS0 n : ℝ) + 1) * (6 * (aliasBitBound c n : ℝ) * (aliasLp n : ℝ))) *
          ((2 : ℝ) ^ ((binEntropy2 ((aliasS0 n : ℝ) / (n : ℝ)) + (aliasS0 n : ℝ) / (n : ℝ)) *
            (n : ℝ)) / (2 : ℝ) ^ aliasLp n) := by ring
    _ ≤ (156 * (n : ℝ) ^ (c + 3)) * (2 * (2 : ℝ) ^ (-(1 / 100000 : ℝ) * (n : ℝ))) :=
          mul_le_mul hpoly hpow_comb (by positivity) (by positivity)
    _ = 312 * (n : ℝ) ^ (c + 3) * (2 : ℝ) ^ (-(1 / 100000 : ℝ) * (n : ℝ)) := by ring
    _ ≤ 1 / 384 := hn₁ n hn_n1

/-! ### Part 3: Concrete Subset Sum Phase 4 Algorithm & Specifications -/

/-- Exactness predicate for Subset Sum Phase 4 (`pairDiscrepancy ≠ 0`). -/
def ssIsNonzeroDisc {n : ℕ} (a : Fin n → ℕ) (t : ℕ) (u : Fin n → Fin (12 * n))
    (s : Fin (12 * n ^ 2 + 1)) (F X_L X_R : Finset (Fin n)) : Bool :=
  decide (pairDiscrepancy (fun i => (transformedWeight a u i : ℤ)) F
    (((1 + 12 * n ^ 2) * t + s.val : ℕ) : ℤ) X_L X_R ≠ 0)

/-- Raw Subset Sum Phase 4 extracted aliases per target `s : Fin (12 * n^2 + 1)`. -/
noncomputable def ssAliasRawOut {n : ℕ} (a : Fin n → ℕ) (t : ℕ) (u : Fin n → Fin (12 * n))
    (P : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)}) (ω : AliasCoins n)
    (s : Fin (12 * n ^ 2 + 1)) : Finset (Finset (Fin n)) :=
  Finset.univ.biUnion fun tr : Fin (aliasNumTrials n) =>
    aliasTrialOut (fun i => (transformedWeight a u i : ZMod P.1))
      ((((1 + 12 * n ^ 2) * t + s.val : ℕ) : ZMod P.1)) (ssIsNonzeroDisc a t u s) (ω tr)

/-- Raw Subset Sum Phase 4 work across all `12 * n^2 + 1` targets and `T` trials. -/
noncomputable def ssAliasRawWork {n : ℕ} (a : Fin n → ℕ) (t : ℕ) (u : Fin n → Fin (12 * n))
    (P : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)}) (ω : AliasCoins n) : ℝ :=
  ∑ s : Fin (12 * n ^ 2 + 1), ∑ tr : Fin (aliasNumTrials n),
    aliasTrialRawWork (fun i => (transformedWeight a u i : ZMod P.1))
      ((((1 + 12 * n ^ 2) * t + s.val : ℕ) : ZMod P.1)) (ssIsNonzeroDisc a t u s) (ω tr)

/-- Hard-capped Subset Sum Phase 4 alias extractor: returns `(aborted, aliasSets)`. -/
noncomputable def ssAliasAlg (c : ℕ) {n : ℕ} (a : Fin n → ℕ) (t : ℕ) (u : Fin n → Fin (12 * n))
    (P : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)}) (ω : AliasCoins n) :
    Bool × (Fin (12 * n ^ 2 + 1) → Finset (Finset (Fin n))) :=
  let raw := ssAliasRawWork a t u P ω
  if aliasWorkCap c n < raw then (true, fun _ => ∅) else (false, ssAliasRawOut a t u P ω)

/-- Hard-capped Subset Sum Phase 4 work counter (bounded by `aliasWorkCap c n`). -/
noncomputable def ssAliasWork (c : ℕ) {n : ℕ} (a : Fin n → ℕ) (t : ℕ) (u : Fin n → Fin (12 * n))
    (P : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)}) (ω : AliasCoins n) : ℝ :=
  min (ssAliasRawWork a t u P ω) (aliasWorkCap c n)

lemma ssAliasAlg_aborted_iff (c : ℕ) {n : ℕ} (a : Fin n → ℕ) (t : ℕ) (u : Fin n → Fin (12 * n))
    (P : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)}) (ω : AliasCoins n) :
    (ssAliasAlg c a t u P ω).1 = true ↔ aliasWorkCap c n < ssAliasRawWork a t u P ω := by
  unfold ssAliasAlg; dsimp only; split_ifs with h <;> simp [h]

lemma ssAliasAlg_out_of_not_aborted (c : ℕ) {n : ℕ} (a : Fin n → ℕ) (t : ℕ)
    (u : Fin n → Fin (12 * n)) (P : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)}) (ω : AliasCoins n)
    (hno : (ssAliasAlg c a t u P ω).1 = false) :
    (ssAliasAlg c a t u P ω).2 = ssAliasRawOut a t u P ω := by
  have hncap : ¬ aliasWorkCap c n < ssAliasRawWork a t u P ω := by
    intro hlt; have := (ssAliasAlg_aborted_iff c a t u P ω).mpr hlt; rw [hno] at this; cases this
  unfold ssAliasAlg; simp [hncap]

lemma ssAliasRawWork_nonneg {n : ℕ} (a : Fin n → ℕ) (t : ℕ) (u : Fin n → Fin (12 * n))
    (P : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)}) (ω : AliasCoins n) :
    0 ≤ ssAliasRawWork a t u P ω :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => aliasTrialRawWork_nonneg _ _ _ _

lemma ssAliasWork_nonneg (c : ℕ) {n : ℕ} (a : Fin n → ℕ) (t : ℕ) (u : Fin n → Fin (12 * n))
    (P : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)}) (ω : AliasCoins n) :
    0 ≤ ssAliasWork c a t u P ω :=
  le_min (ssAliasRawWork_nonneg a t u P ω) (aliasWorkCap_nonneg c n)

lemma ssAliasWork_le_cap (c : ℕ) {n : ℕ} (a : Fin n → ℕ) (t : ℕ) (u : Fin n → Fin (12 * n))
    (P : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)}) (ω : AliasCoins n) :
    ssAliasWork c a t u P ω ≤ aliasWorkCap c n :=
  min_le_right _ _

/-- Total cancellation cost across all MVV targets `s` emitted by `ssAliasAlg` is deterministically
bounded by `aliasWorkCap c n`. -/
lemma ssAliasAlg_card_sum_le_cap (c : ℕ) {n : ℕ} (a : Fin n → ℕ) (t : ℕ)
    (u : Fin n → Fin (12 * n)) (P : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)})
    (ω : AliasCoins n) :
    ∑ s : Fin (12 * n ^ 2 + 1),
      ((n : ℝ) + 1) * (((ssAliasAlg c a t u P ω).2 s).card : ℝ) ≤ aliasWorkCap c n := by
  classical
  unfold ssAliasAlg
  dsimp only
  split_ifs with hcap
  · simp [aliasWorkCap_nonneg c n]
  · push Not at hcap
    refine (Finset.sum_le_sum fun s _ => ?_).trans hcap
    have hcard : (ssAliasRawOut a t u P ω s).card ≤
        ∑ tr : Fin (aliasNumTrials n),
          (aliasTrialOut (fun i => (transformedWeight a u i : ZMod P.1))
            ((((1 + 12 * n ^ 2) * t + s.val : ℕ) : ZMod P.1))
            (ssIsNonzeroDisc a t u s) (ω tr)).card :=
      Finset.card_biUnion_le
    have hR : ((n : ℝ) + 1) * ((ssAliasRawOut a t u P ω s).card : ℝ) ≤
        ∑ tr : Fin (aliasNumTrials n),
          ((n : ℝ) + 1) *
            ((aliasTrialOut (fun i => (transformedWeight a u i : ZMod P.1))
              ((((1 + 12 * n ^ 2) * t + s.val : ℕ) : ZMod P.1))
              (ssIsNonzeroDisc a t u s) (ω tr)).card : ℝ) := by
      have hcast : ((ssAliasRawOut a t u P ω s).card : ℝ) ≤
          ∑ tr : Fin (aliasNumTrials n),
            ((aliasTrialOut (fun i => (transformedWeight a u i : ZMod P.1))
              ((((1 + 12 * n ^ 2) * t + s.val : ℕ) : ZMod P.1))
              (ssIsNonzeroDisc a t u s) (ω tr)).card : ℝ) := by
        exact_mod_cast hcard
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hcast (by positivity)
    exact hR.trans (Finset.sum_le_sum fun tr _ => aliasTrialOut_card_mul_le_rawWork _ _ _ _)

private lemma ss_pairDiscrepancy_eq_zero_iff_disjoint {n : ℕ} (c : Fin n → ℕ) (T : ℕ)
    (F : Finset (Fin n)) {X_L X_R : Finset (Fin n)} (hdisj : Disjoint X_L X_R) :
    pairDiscrepancy (fun i => (c i : ℤ)) F (T : ℤ) X_L X_R = 0 ↔
      ∑ i ∈ symmDiff (X_L ∪ X_R) F, c i = T := by
  rw [pairDiscrepancy_def, ← Finset.sum_union hdisj, flipTarget_def]
  have hflip := flip_bijection_sum (fun i => (c i : ℤ)) (symmDiff (X_L ∪ X_R) F) F
  rw [symmDiff_symmDiff_cancel_right F (X_L ∪ X_R)] at hflip
  rw [hflip]
  have hcast : ∑ i ∈ symmDiff (X_L ∪ X_R) F, (c i : ℤ) =
      ((∑ i ∈ symmDiff (X_L ∪ X_R) F, c i : ℕ) : ℤ) := (Nat.cast_sum _ _).symm
  rw [hcast]
  omega

private lemma ss_mod_match_dvd_pairDiscrepancy {n P : ℕ} (c : Fin n → ℕ) (T : ℕ)
    (F X_L X_R : Finset (Fin n))
    (hmod : modValF (fun i => (c i : ZMod P)) F X_L + modValF (fun i => (c i : ZMod P)) F X_R =
      tgtModF (fun i => (c i : ZMod P)) (T : ZMod P) F) :
    (P : ℤ) ∣ pairDiscrepancy (fun i => (c i : ℤ)) F (T : ℤ) X_L X_R := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, pairDiscrepancy_def, flipTarget_def]
  push_cast
  have hcast_fw : ∀ S : Finset (Fin n),
      (∑ i ∈ S, (flipWeight (fun j => (c j : ℤ)) F i : ZMod P)) =
      modValF (fun i => (c i : ZMod P)) F S := fun S => by
    rw [modValF_eq_sum_ite]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [flipWeight_def]
    by_cases hi : i ∈ F <;> simp [hi]
  rw [hcast_fw X_L, hcast_fw X_R, hmod, tgtModF_def]; ring

private lemma ss_transformedWeight_lt {n b : ℕ} (hn : 2 ≤ n) {a : Fin n → ℕ}
    (ha : ∀ i, a i < 2 ^ b) (u : Fin n → Fin (12 * n)) (i : Fin n) :
    transformedWeight a u i < 15 * n ^ 2 * 2 ^ b := by
  rw [transformedWeight_def, valPos_def]
  have hai : a i + 1 ≤ 2 ^ b := ha i
  have hui : (u i).val + 1 ≤ 12 * n := (u i).isLt
  have h2b : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by norm_num)
  have h12n : n * (12 * n) = 12 * n ^ 2 := by ring
  rw [h12n]
  have hmul : (1 + 12 * n ^ 2) * a i + (1 + 12 * n ^ 2) ≤ (1 + 12 * n ^ 2) * 2 ^ b := by
    have : (1 + 12 * n ^ 2) * (a i + 1) ≤ (1 + 12 * n ^ 2) * 2 ^ b :=
      Nat.mul_le_mul_left _ hai
    linarith
  have h2n2 : 12 * n ≤ 2 * n ^ 2 * 2 ^ b + 12 * n ^ 2 := by
    have hsq : 12 * n ≤ 12 * n ^ 2 := by nlinarith
    omega
  have h14 : (1 + 12 * n ^ 2) * 2 ^ b + 2 * n ^ 2 * 2 ^ b ≤ 15 * n ^ 2 * 2 ^ b := by
    have : 1 + 12 * n ^ 2 + 2 * n ^ 2 ≤ 15 * n ^ 2 := by nlinarith
    have := Nat.mul_le_mul_right (2 ^ b) this
    linarith
  omega

private lemma ss_pairDiscrepancy_natAbs_lt {c n b : ℕ} (hn : 20 ≤ n) (hb : b ≤ n ^ c)
    {a : Fin n → ℕ} (ha : ∀ i, a i < 2 ^ b) {t : ℕ} (ht : t ≤ ∑ i : Fin n, a i)
    (u : Fin n → Fin (12 * n)) (s : Fin (12 * n ^ 2 + 1)) (F X_L X_R : Finset (Fin n)) :
    (pairDiscrepancy (fun i => (transformedWeight a u i : ℤ)) F
      (((1 + 12 * n ^ 2) * t + s.val : ℕ) : ℤ) X_L X_R).natAbs < 2 ^ aliasBitBound c n := by
  have hcw : ∀ i : Fin n, transformedWeight a u i < 15 * n ^ 2 * 2 ^ b :=
    ss_transformedWeight_lt (by omega) ha u
  have hsum_cw : ∑ i : Fin n, transformedWeight a u i ≤ 15 * n ^ 3 * 2 ^ b := by
    calc
      ∑ i : Fin n, transformedWeight a u i ≤ ∑ _i : Fin n, (15 * n ^ 2 * 2 ^ b) :=
        Finset.sum_le_sum fun i _ => (hcw i).le
      _ = 15 * n ^ 3 * 2 ^ b := by simp; ring
  have hsum_sub : ∀ S : Finset (Fin n),
      |∑ i ∈ S, flipWeight (fun j => (transformedWeight a u j : ℤ)) F i| ≤
      ((15 * n ^ 3 * 2 ^ b : ℕ) : ℤ) := fun S => by
    calc
      |∑ i ∈ S, flipWeight (fun j => (transformedWeight a u j : ℤ)) F i|
          ≤ ∑ i ∈ S, |flipWeight (fun j => (transformedWeight a u j : ℤ)) F i| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ S, (transformedWeight a u i : ℤ) :=
            Finset.sum_congr rfl fun i _ => by
              rw [flipWeight_def]; by_cases hi : i ∈ F <;> simp [hi]
      _ ≤ ∑ i : Fin n, (transformedWeight a u i : ℤ) :=
            Finset.sum_le_univ_sum_of_nonneg fun i => Nat.cast_nonneg _
      _ = ((∑ i : Fin n, transformedWeight a u i : ℕ) : ℤ) := (Nat.cast_sum _ _).symm
      _ ≤ ((15 * n ^ 3 * 2 ^ b : ℕ) : ℤ) := by exact_mod_cast hsum_cw
  have hsum_F : ∑ i ∈ F, (transformedWeight a u i : ℤ) ≤ ((15 * n ^ 3 * 2 ^ b : ℕ) : ℤ) := by
    calc
      ∑ i ∈ F, (transformedWeight a u i : ℤ)
          ≤ ∑ i : Fin n, (transformedWeight a u i : ℤ) :=
            Finset.sum_le_univ_sum_of_nonneg fun i => Nat.cast_nonneg _
      _ ≤ ((15 * n ^ 3 * 2 ^ b : ℕ) : ℤ) := by rw [← Nat.cast_sum]; exact_mod_cast hsum_cw
  have ht_le : t ≤ n * 2 ^ b := by
    calc
      t ≤ ∑ i : Fin n, a i := ht
      _ ≤ ∑ _i : Fin n, 2 ^ b := Finset.sum_le_sum fun i _ => (ha i).le
      _ = n * 2 ^ b := by simp
  have hts_le : (1 + 12 * n ^ 2) * t + s.val ≤ 15 * n ^ 3 * 2 ^ b := by
    have hs_le : s.val ≤ 12 * n ^ 2 := Nat.lt_succ_iff.mp s.isLt
    have h2b : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by norm_num)
    have hmul : (1 + 12 * n ^ 2) * t ≤ (1 + 12 * n ^ 2) * (n * 2 ^ b) :=
      Nat.mul_le_mul_left _ ht_le
    have h1 : (1 + 12 * n ^ 2) * (n * 2 ^ b) = (n + 12 * n ^ 3) * 2 ^ b := by ring
    have h2 : n + 12 * n ^ 3 + 12 * n ^ 2 ≤ 15 * n ^ 3 := by
      have hcube : n ^ 3 = n * n ^ 2 := by ring
      nlinarith
    have h2' : (n + 12 * n ^ 3) * 2 ^ b + 12 * n ^ 2 ≤ 15 * n ^ 3 * 2 ^ b := by
      have : 12 * n ^ 2 ≤ 12 * n ^ 2 * 2 ^ b := Nat.le_mul_of_pos_right _ h2b
      have hmul2 : (n + 12 * n ^ 3 + 12 * n ^ 2) * 2 ^ b ≤ 15 * n ^ 3 * 2 ^ b :=
        Nat.mul_le_mul_right _ h2
      linarith
    linarith
  have hdisc_abs : |pairDiscrepancy (fun i => (transformedWeight a u i : ℤ)) F
      (((1 + 12 * n ^ 2) * t + s.val : ℕ) : ℤ) X_L X_R| ≤ ((60 * n ^ 3 * 2 ^ b : ℕ) : ℤ) := by
    rw [pairDiscrepancy_def, flipTarget_def]
    have hL := abs_le.mp (hsum_sub X_L)
    have hR := abs_le.mp (hsum_sub X_R)
    have hF0 : (0 : ℤ) ≤ ∑ i ∈ F, (transformedWeight a u i : ℤ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have htsZ : (((1 + 12 * n ^ 2) * t + s.val : ℕ) : ℤ) ≤ ((15 * n ^ 3 * 2 ^ b : ℕ) : ℤ) := by
      exact_mod_cast hts_le
    have hts0 : (0 : ℤ) ≤ (((1 + 12 * n ^ 2) * t + s.val : ℕ) : ℤ) := Nat.cast_nonneg _
    rw [abs_le]
    push_cast at hL hR hF0 hsum_F htsZ hts0 ⊢
    constructor <;> linarith
  have hnat_le : (pairDiscrepancy (fun i => (transformedWeight a u i : ℤ)) F
      (((1 + 12 * n ^ 2) * t + s.val : ℕ) : ℤ) X_L X_R).natAbs ≤ 60 * n ^ 3 * 2 ^ b := by
    have h1 : ((pairDiscrepancy (fun i => (transformedWeight a u i : ℤ)) F
        (((1 + 12 * n ^ 2) * t + s.val : ℕ) : ℤ) X_L X_R).natAbs : ℤ) ≤
        ((60 * n ^ 3 * 2 ^ b : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs]; exact hdisc_abs
    exact_mod_cast h1
  have h60 : 60 * n ^ 3 * 2 ^ b < 2 ^ (3 * n + 6 + b) := by
    have hn_pow : n < 2 ^ n := Nat.lt_two_pow_self
    have hcube : n ^ 3 < 2 ^ (3 * n) := by
      calc
        n ^ 3 < (2 ^ n) ^ 3 := Nat.pow_lt_pow_left hn_pow (by norm_num)
        _ = 2 ^ (3 * n) := by rw [← pow_mul, mul_comm]
    have h2b : 0 < 2 ^ b := by positivity
    have hlt : 60 * n ^ 3 < 64 * 2 ^ (3 * n) := by omega
    calc
      60 * n ^ 3 * 2 ^ b < 64 * 2 ^ (3 * n) * 2 ^ b := Nat.mul_lt_mul_of_pos_right hlt h2b
      _ = 2 ^ (3 * n + 6 + b) := by
        rw [show (64 : ℕ) = 2 ^ 6 by norm_num, ← pow_add, ← pow_add]; congr 1; ring
  refine lt_of_le_of_lt hnat_le (lt_of_lt_of_le h60 ?_)
  refine Nat.pow_le_pow_right (by norm_num) ?_
  unfold aliasBitBound
  nlinarith

/-- **Soundness of Subset Sum Phase 4 (`ssAliasAlg_sound`):** if not aborted, every emitted `I`
belongs to the modular bin of `s` and is a genuine alias (`sum_{i in I} c_i != t_s`). -/
theorem ssAliasAlg_sound (c : ℕ) {n : ℕ} (a : Fin n → ℕ) (t : ℕ) (u : Fin n → Fin (12 * n))
    (P : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)}) (ω : AliasCoins n)
    (hno : (ssAliasAlg c a t u P ω).1 = false) (s : Fin (12 * n ^ 2 + 1)) {I : Finset (Fin n)}
    (hI : I ∈ (ssAliasAlg c a t u P ω).2 s) :
    ∑ i ∈ I, (transformedWeight a u i : ZMod P.1) =
      (((1 + 12 * n ^ 2) * t + s.val : ℕ) : ZMod P.1) ∧
    ∑ i ∈ I, transformedWeight a u i ≠ (1 + 12 * n ^ 2) * t + s.val := by
  classical
  rw [ssAliasAlg_out_of_not_aborted c a t u P ω hno] at hI
  unfold ssAliasRawOut at hI
  rcases Finset.mem_biUnion.mp hI with ⟨tr, _, htr⟩
  obtain ⟨hmod, X_L, X_R, hdisj, hsymm, hnz⟩ := aliasTrialOut_sound _ _ _ _ htr
  refine ⟨hmod, ?_⟩
  unfold ssIsNonzeroDisc at hnz
  rw [decide_eq_true_eq] at hnz
  rw [← hsymm]
  exact mt (ss_pairDiscrepancy_eq_zero_iff_disjoint _ _ _ hdisj).mpr hnz

/-- **Good-Prime Predicate for Subset Sum Phase 4.** -/
def ssGoodPrime {n : ℕ} (a : Fin n → ℕ) (u : Fin n → Fin (12 * n))
    (P : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)}) : Prop :=
  ∀ S : Finset (Fin n), S.card = aliasS0 n →
    ∀ Y₁ ⊆ S, ∀ Y₂ ⊆ S,
      (∑ i ∈ Y₁, (transformedWeight a u i : ZMod P.1) =
        ∑ i ∈ Y₂, (transformedWeight a u i : ZMod P.1)) →
      ∑ i ∈ Y₁, transformedWeight a u i = ∑ i ∈ Y₂, transformedWeight a u i

/-- **Subset Sum Good-Prime Failure Probability (`<= 1 / 192`):**
By Sharpened Lemma 5.2 on `additiveSparseDisc (transformedWeight a u)`. -/
theorem ssAlias_goodPrime_fail_prob_le (c : ℕ) :
    ∃ n₀ : ℕ, 40 ≤ n₀ ∧ ∀ {n b : ℕ}, n₀ ≤ n → b ≤ n ^ c →
      ∀ (a : Fin n → ℕ) (u : Fin n → Fin (12 * n)), (∀ i, a i < 2 ^ b) →
      unifProb (fun P : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)} => ¬ ssGoodPrime a u P) ≤
        1 / 192 := by
  obtain ⟨n₁, hn₁_40, hn₁⟩ := prime_good_sparse_fail_prob_le c
  refine ⟨n₁, hn₁_40, fun {n b} hn hb a u ha => ?_⟩
  have h2 : 2 ≤ n := by omega
  let disc : Finset (Fin n) × Finset (Fin n) → ℤ :=
    additiveSparseDisc (fun i => (transformedWeight a u i : ℤ))
  have hB : ∀ v ∈ sparsePairs n (aliasS0 n), disc v ≠ 0 →
      (disc v).natAbs < 2 ^ aliasBitBound c n := fun v _ _ => by
    have hcw : ∀ i, transformedWeight a u i < 15 * n ^ 2 * 2 ^ b :=
      ss_transformedWeight_lt h2 ha u
    have hsum_le : ∀ S : Finset (Fin n), ∑ i ∈ S, transformedWeight a u i ≤ 15 * n ^ 3 * 2 ^ b :=
      fun S => by
        calc
          ∑ i ∈ S, transformedWeight a u i ≤ ∑ i : Fin n, transformedWeight a u i :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          _ ≤ ∑ _i : Fin n, (15 * n ^ 2 * 2 ^ b) := Finset.sum_le_sum fun i _ => (hcw i).le
          _ = 15 * n ^ 3 * 2 ^ b := by simp; ring
    have hnat : (disc v).natAbs ≤ 15 * n ^ 3 * 2 ^ b := by
      dsimp only [disc]; rw [additiveSparseDisc_def, ← Nat.cast_sum, ← Nat.cast_sum]
      have h1 := hsum_le v.1; have h2' := hsum_le v.2; omega
    have h60 : 15 * n ^ 3 * 2 ^ b < 2 ^ (3 * n + 6 + b) := by
      have hn_pow : n < 2 ^ n := Nat.lt_two_pow_self
      have hcube : n ^ 3 < 2 ^ (3 * n) := by
        calc n ^ 3 < (2 ^ n) ^ 3 := Nat.pow_lt_pow_left hn_pow (by norm_num)
          _ = 2 ^ (3 * n) := by rw [← pow_mul, mul_comm]
      have h2b : 0 < 2 ^ b := by positivity
      have hlt : 15 * n ^ 3 < 64 * 2 ^ (3 * n) := by omega
      calc
        15 * n ^ 3 * 2 ^ b < 64 * 2 ^ (3 * n) * 2 ^ b := Nat.mul_lt_mul_of_pos_right hlt h2b
        _ = 2 ^ (3 * n + 6 + b) := by
          rw [show (64 : ℕ) = 2 ^ 6 by norm_num, ← pow_add, ← pow_add]; congr 1; ring
    refine lt_of_le_of_lt hnat (lt_of_lt_of_le h60 (Nat.pow_le_pow_right (by norm_num) ?_))
    unfold aliasBitBound; nlinarith
  have hmono : ∀ P : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)}, ¬ ssGoodPrime a u P →
      ∃ v ∈ sparsePairs n (aliasS0 n), disc v ≠ 0 ∧ (P.1 : ℤ) ∣ disc v := fun P hng => by
    unfold ssGoodPrime at hng; push Not at hng
    rcases hng with ⟨S, hSc, Y₁, hY₁, Y₂, hY₂, hmod, hne⟩
    refine ⟨(Y₁ \ Y₂, Y₂ \ Y₁), subset_diff_mem_sparsePairs hSc.le hY₁ hY₂, ?_, ?_⟩
    · dsimp only [disc]; rw [additiveSparseDisc_def]; dsimp only
      have h1 : ∑ i ∈ Y₁, transformedWeight a u i =
          (∑ i ∈ Y₁ \ Y₂, transformedWeight a u i) + ∑ i ∈ Y₁ ∩ Y₂, transformedWeight a u i := by
        rw [← Finset.sum_union (Finset.disjoint_sdiff_inter Y₁ Y₂), Finset.sdiff_union_inter]
      have h2' : ∑ i ∈ Y₂, transformedWeight a u i =
          (∑ i ∈ Y₂ \ Y₁, transformedWeight a u i) + ∑ i ∈ Y₁ ∩ Y₂, transformedWeight a u i := by
        rw [← Finset.sum_union (by rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter Y₂ Y₁),
          Finset.inter_comm, Finset.sdiff_union_inter]
      rw [← Nat.cast_sum, ← Nat.cast_sum]
      intro hz; apply hne; omega
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      dsimp only [disc]; rw [additiveSparseDisc_def]; dsimp only
      have h1 : ∑ i ∈ Y₁, (transformedWeight a u i : ZMod P.1) =
          (∑ i ∈ Y₁ \ Y₂, (transformedWeight a u i : ZMod P.1)) +
          ∑ i ∈ Y₁ ∩ Y₂, (transformedWeight a u i : ZMod P.1) := by
        rw [← Finset.sum_union (Finset.disjoint_sdiff_inter Y₁ Y₂), Finset.sdiff_union_inter]
      have h2' : ∑ i ∈ Y₂, (transformedWeight a u i : ZMod P.1) =
          (∑ i ∈ Y₂ \ Y₁, (transformedWeight a u i : ZMod P.1)) +
          ∑ i ∈ Y₁ ∩ Y₂, (transformedWeight a u i : ZMod P.1) := by
        rw [← Finset.sum_union (by rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter Y₂ Y₁),
          Finset.inter_comm, Finset.sdiff_union_inter]
      push_cast; rw [h1, h2'] at hmod
      exact sub_eq_zero.mpr (add_right_cancel hmod)
  exact (unifProb_mono hmono).trans ((hn₁ n hn disc hB).trans (by norm_num))

/-- **Subset Sum Phase 4 Work-Cap Failure Probability (`<= 1 / 48`):**
Markov inequality on `E_{P, ω}[ssAliasRawWork] <= aliasWorkExpBound c n`. -/
theorem ssAlias_workCap_fail_prob_le (c : ℕ) {n b : ℕ} (hn : 500 ≤ n) (hb : b ≤ n ^ c)
    (a : Fin n → ℕ) (ha : ∀ i, a i < 2 ^ b) (t : ℕ) (ht : t ≤ ∑ i : Fin n, a i)
    (u : Fin n → Fin (12 * n)) :
    unifProb (fun p : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)} × AliasCoins n =>
      aliasWorkCap c n < ssAliasRawWork a t u p.1 p.2) ≤ 1 / 48 := by
  classical
  have hmark := unifProb_markov
    (fun p : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)} × AliasCoins n =>
      ssAliasRawWork_nonneg a t u p.1 p.2) (aliasWorkCap_pos c n)
  refine (unifProb_mono fun _ h => le_of_lt h).trans (hmark.trans ?_)
  have hexp_le : unifAvg (fun p : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)} × AliasCoins n =>
      ssAliasRawWork a t u p.1 p.2) ≤ aliasWorkExpBound c n := by
    unfold ssAliasRawWork
    rw [unifAvg_sum]
    have hs_le : ∀ s : Fin (12 * n ^ 2 + 1),
        unifAvg (fun p : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)} × AliasCoins n =>
          ∑ tr : Fin (aliasNumTrials n),
            aliasTrialRawWork (fun i => (transformedWeight a u i : ZMod p.1.1))
              ((((1 + 12 * n ^ 2) * t + s.val : ℕ) : ZMod p.1.1))
              (ssIsNonzeroDisc a t u s) (p.2 tr)) ≤
        (aliasNumTrials n : ℝ) * (
          aliasTrialBuildListBound n +
          ((aliasS0 n : ℝ) + 1) * ((n : ℝ) + 1) * (2 / (2 : ℝ) ^ aliasLq n) *
            (2 : ℝ) ^ (((n - aliasM n : ℕ) : ℝ) +
              2 * (aliasM n : ℝ) * binEntropy2 ((14 / 37 : ℝ) / 2)) *
            (6 * (aliasBitBound c n : ℝ) * (aliasLp n : ℝ) / (2 : ℝ) ^ aliasLp n)) := fun s => by
      rw [unifAvg_sum]
      have htr_le : ∀ tr : Fin (aliasNumTrials n),
          unifAvg (fun p : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)} × AliasCoins n =>
            aliasTrialRawWork (fun i => (transformedWeight a u i : ZMod p.1.1))
              ((((1 + 12 * n ^ 2) * t + s.val : ℕ) : ZMod p.1.1))
              (ssIsNonzeroDisc a t u s) (p.2 tr)) ≤
          aliasTrialBuildListBound n +
          ((aliasS0 n : ℝ) + 1) * ((n : ℝ) + 1) * (2 / (2 : ℝ) ^ aliasLq n) *
            (2 : ℝ) ^ (((n - aliasM n : ℕ) : ℝ) +
              2 * (aliasM n : ℝ) * binEntropy2 ((14 / 37 : ℝ) / 2)) *
            (6 * (aliasBitBound c n : ℝ) * (aliasLp n : ℝ) / (2 : ℝ) ^ aliasLp n) := fun tr => by
        let trialFn : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)} → AliasTrialCoin n → ℝ :=
          fun P tc =>
            aliasTrialRawWork (fun i => (transformedWeight a u i : ZMod P.1))
              ((((1 + 12 * n ^ 2) * t + s.val : ℕ) : ZMod P.1))
              (ssIsNonzeroDisc a t u s) tc
        change unifAvg (fun p : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)} × AliasCoins n =>
          trialFn p.1 (p.2 tr)) ≤ _
        rw [unifAvg_prod (fun P (ω : AliasCoins n) => trialFn P (ω tr))]
        have hmarg : ∀ P : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)},
            unifAvg (fun ω : AliasCoins n => trialFn P (ω tr)) =
            unifAvg (fun tc : AliasTrialCoin n => trialFn P tc) := fun P => by
          let eTr : AliasCoins n ≃
              AliasTrialCoin n × ({j : Fin (aliasNumTrials n) // j ≠ tr} → AliasTrialCoin n) :=
            Equiv.piSplitAt tr (fun _ => AliasTrialCoin n)
          rw [← unifAvg_equiv eTr.symm]
          have hfst : ∀ p : AliasTrialCoin n ×
              ({j : Fin (aliasNumTrials n) // j ≠ tr} → AliasTrialCoin n),
              eTr.symm p tr = p.1 := fun p => by simp [eTr]
          simp_rw [hfst]
          rw [unifAvg_prod (fun tc _ => trialFn P tc)]
          simp_rw [unifAvg_const]
        simp_rw [hmarg]
        rw [← unifAvg_prod trialFn]
        let eSplit : ({p : ℕ // p ∈ dyadicPrimePool (aliasLp n)} × AliasTrialCoin n) ≃
            (Equiv.Perm (Fin n) × (Fin n → Bool) × {q : ℕ // q ∈ dyadicPrimePool (aliasLq n)}) ×
            ({p : ℕ // p ∈ dyadicPrimePool (aliasLp n)} × Fin (dyadicPrimeProd (aliasLq n))) :=
          { toFun := fun x => ((x.2.1, x.2.2.1, x.2.2.2.1), (x.1, x.2.2.2.2))
            invFun := fun y => (y.2.1, (y.1.1, y.1.2.1, y.1.2.2, y.2.2))
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [← unifAvg_equiv eSplit.symm]
        change unifAvg (fun y : (Equiv.Perm (Fin n) × (Fin n → Bool) ×
            {q : ℕ // q ∈ dyadicPrimePool (aliasLq n)}) ×
            ({p : ℕ // p ∈ dyadicPrimePool (aliasLp n)} × Fin (dyadicPrimeProd (aliasLq n))) =>
          trialFn y.2.1 (y.1.1, y.1.2.1, y.1.2.2, y.2.2)) ≤ _
        rw [unifAvg_prod (fun (sfq : Equiv.Perm (Fin n) × (Fin n → Bool) ×
            {q : ℕ // q ∈ dyadicPrimePool (aliasLq n)})
          (Pr : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)} × Fin (dyadicPrimeProd (aliasLq n))) =>
          trialFn Pr.1 (sfq.1, sfq.2.1, sfq.2.2, Pr.2))]
        refine (unifAvg_le_of_pointwise fun ⟨σ, f, q⟩ => ?_).trans (unifAvg_const _).le
        rw [unifAvg_prod (fun (P : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)})
          (rIdx : Fin (dyadicPrimeProd (aliasLq n))) => trialFn P (σ, f, q, rIdx))]
        have hP_pt : ∀ P : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)},
            unifAvg (fun rIdx : Fin (dyadicPrimeProd (aliasLq n)) => trialFn P (σ, f, q, rIdx)) ≤
            aliasTrialBuildListBound n +
            ((n : ℝ) + 1) * (2 / (2 : ℝ) ^ aliasLq n) *
              ∑ k : Fin (aliasS0 n + 1),
                (((aliasDomainL n σ k ×ˢ aliasDomainR n σ k).filter fun pr =>
                  pairDiscrepancy (fun i => (transformedWeight a u i : ℤ)) (aliasFlipSet f)
                    (((1 + 12 * n ^ 2) * t + s.val : ℕ) : ℤ) pr.1 pr.2 ≠ 0 ∧
                  (P.1 : ℤ) ∣ pairDiscrepancy (fun i => (transformedWeight a u i : ℤ))
                    (aliasFlipSet f) (((1 + 12 * n ^ 2) * t + s.val : ℕ) : ℤ) pr.1 pr.2).card
                  : ℝ) :=
          fun P => by
            refine (expected_aliasTrialRawWork_rIdx_le hn _ _ _ σ f q).trans ?_
            refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_)
              (by positivity))
            refine Nat.cast_le.mpr (Finset.card_le_card fun pr hpr => ?_)
            rcases Finset.mem_filter.mp hpr with ⟨hdom, hmod, hnz⟩
            unfold ssIsNonzeroDisc at hnz; rw [decide_eq_true_eq] at hnz
            exact Finset.mem_filter.mpr ⟨hdom, hnz,
              ss_mod_match_dvd_pairDiscrepancy _ _ _ _ _ hmod⟩
        refine (unifAvg_le_of_pointwise hP_pt).trans ?_
        rw [unifAvg_add, unifAvg_const, unifAvg_mul_left, unifAvg_sum]
        refine add_le_add le_rfl ?_
        have hk_P : ∀ k : Fin (aliasS0 n + 1),
            unifAvg (fun P : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)} =>
              (((aliasDomainL n σ k ×ˢ aliasDomainR n σ k).filter fun pr =>
                pairDiscrepancy (fun i => (transformedWeight a u i : ℤ)) (aliasFlipSet f)
                  (((1 + 12 * n ^ 2) * t + s.val : ℕ) : ℤ) pr.1 pr.2 ≠ 0 ∧
                (P.1 : ℤ) ∣ pairDiscrepancy (fun i => (transformedWeight a u i : ℤ))
                  (aliasFlipSet f) (((1 + 12 * n ^ 2) * t + s.val : ℕ) : ℤ) pr.1 pr.2).card : ℝ)) ≤
            (2 : ℝ) ^ (((n - aliasM n : ℕ) : ℝ) +
              2 * (aliasM n : ℝ) * binEntropy2 ((14 / 37 : ℝ) / 2)) *
              (6 * (aliasBitBound c n : ℝ) * (aliasLp n : ℝ) / (2 : ℝ) ^ aliasLp n) := fun k => by
          refine (expected_prime_div_pairs_le (aliasLp_ge_14 n) _ _ (fun pr _ _ =>
            ss_pairDiscrepancy_natAbs_lt (by omega) hb ha ht u s _ pr.1 pr.2)).trans ?_
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [Finset.card_product, Nat.cast_mul, card_aliasDomainL, card_aliasDomainR]
          push_cast
          have hsz := (aliasSplitNL_size_bounds (by omega : 20 ≤ n)
            (Nat.lt_succ_iff.mp k.isLt)).2.2.2.2
          rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
          exact hsz
        have hsum_P := Finset.sum_le_sum (s := Finset.univ) fun k _ => hk_P k
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_P
        have hmul_P := mul_le_mul_of_nonneg_left hsum_P
          (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) * (2 / (2 : ℝ) ^ aliasLq n))
        refine hmul_P.trans_eq ?_
        push_cast; ring
      exact (Finset.sum_le_sum fun tr _ => htr_le tr).trans
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    refine (Finset.sum_le_sum fun s _ => hs_le s).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [aliasWorkExpBound_def]; push_cast; linarith
  have hcap_nn : 0 ≤ aliasWorkCap c n := aliasWorkCap_nonneg c n
  rw [aliasWorkCap_def] at hcap_nn ⊢
  have hdiv : unifAvg (fun p : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)} × AliasCoins n =>
      ssAliasRawWork a t u p.1 p.2) / (48 * aliasWorkExpBound c n) ≤
      aliasWorkExpBound c n / (48 * aliasWorkExpBound c n) :=
    div_le_div_of_nonneg_right hexp_le hcap_nn
  have hsimp : aliasWorkExpBound c n / (48 * aliasWorkExpBound c n) = 1 / 48 := by
    have hne : aliasWorkExpBound c n ≠ 0 := (aliasWorkExpBound_pos c n).ne'
    field_simp [hne]
  linarith

/-- **Subset Sum Phase 4 Completeness (`<= 1 / 96`):**
Conditioned on `ssGoodPrime a u P` and low half-deficiency of `transformedWeight a u`, the
probability over `AliasCoins n` that ANY alias in ANY bin `s : Fin (12 * n^2 + 1)` is missed is at
most `1 / 96`. -/
theorem ssAlias_complete_fail_prob_le :
    ∃ n₀ : ℕ, 20000 ≤ n₀ ∧ ∀ {n : ℕ}, n₀ ≤ n →
      ∀ (a : Fin n → ℕ) (t : ℕ) (u : Fin n → Fin (12 * n))
        (P : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)}),
      ssGoodPrime a u P →
      permMean (fun σ => additiveDeficiency (fun i => (transformedWeight a u i : ℤ))
        (permPrefix (n / 2) σ)) ≤ (11175 / 1000000 : ℝ) * (n : ℝ) →
      unifProb (fun ω : AliasCoins n =>
        ∃ s : Fin (12 * n ^ 2 + 1), ∃ I : Finset (Fin n),
          ∑ i ∈ I, (transformedWeight a u i : ZMod P.1) =
            (((1 + 12 * n ^ 2) * t + s.val : ℕ) : ZMod P.1) ∧
          ∑ i ∈ I, transformedWeight a u i ≠ (1 + 12 * n ^ 2) * t + s.val ∧
          I ∉ ssAliasRawOut a t u P ω s) ≤ 1 / 96 := by
  obtain ⟨n₁, hn₁_20k, hn₁⟩ := alias_completeness_threshold
  refine ⟨n₁, hn₁_20k, fun {n} hn a t u P hGP hlow => ?_⟩
  classical
  obtain ⟨hEnt, hGap⟩ := hn₁ n hn
  have hn20k : 20000 ≤ n := le_trans hn₁_20k hn
  have hP_le : P.1 ≤ 2 ^ n := by
    have hPb := (dyadicPrimePool_bounds (aliasLp_ge_14 n) P.2).2.1
    have hLp := (aliasLp_bounds (by omega : 40 ≤ n)).2
    have hle : aliasLp n + 1 ≤ n := by
      have hR : (aliasLp n : ℝ) + 1 ≤ (n : ℝ) := by
        have hnR : (20000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn20k
        linarith
      exact_mod_cast hR
    exact hPb.le.trans (Nat.pow_le_pow_right (by norm_num) hle)
  have hlowM : permMean (fun σ => monoidDeficiency
      (fun i => Multiplicative.ofAdd (transformedWeight a u i : ℤ)) (permPrefix (n / 2) σ)) ≤
      (11175 / 1000000 : ℝ) * (n : ℝ) := by
    simpa only [← additiveDeficiency_eq_monoid] using hlow
  have hGM : ∀ S : Finset (Fin n), S.card = aliasS0 n → ∀ Y₁ ⊆ S, ∀ Y₂ ⊆ S,
      (∑ i ∈ Y₁, (transformedWeight a u i : ZMod P.1) =
        ∑ i ∈ Y₂, (transformedWeight a u i : ZMod P.1)) →
      ∏ i ∈ Y₁, Multiplicative.ofAdd (transformedWeight a u i : ℤ) =
        ∏ i ∈ Y₂, Multiplicative.ofAdd (transformedWeight a u i : ℤ) :=
    fun S hSc Y₁ hY₁ Y₂ hY₂ hmod => by
      rw [← ofAdd_sum, ← ofAdd_sum, ← Nat.cast_sum, ← Nat.cast_sum, hGP S hSc Y₁ hY₁ Y₂ hY₂ hmod]
  have hunion := unifProb_exists_le (fun s : Fin (12 * n ^ 2 + 1) => fun ω : AliasCoins n =>
    ∃ I : Finset (Fin n),
      ∑ i ∈ I, (transformedWeight a u i : ZMod P.1) =
        (((1 + 12 * n ^ 2) * t + s.val : ℕ) : ZMod P.1) ∧
      ∑ i ∈ I, transformedWeight a u i ≠ (1 + 12 * n ^ 2) * t + s.val ∧
      I ∉ ssAliasRawOut a t u P ω s)
  refine hunion.trans ?_
  have hs_bd : ∀ s : Fin (12 * n ^ 2 + 1),
      unifProb (fun ω : AliasCoins n =>
        ∃ I : Finset (Fin n),
          ∑ i ∈ I, (transformedWeight a u i : ZMod P.1) =
            (((1 + 12 * n ^ 2) * t + s.val : ℕ) : ZMod P.1) ∧
          ∑ i ∈ I, transformedWeight a u i ≠ (1 + 12 * n ^ 2) * t + s.val ∧
          I ∉ ssAliasRawOut a t u P ω s) ≤
      (2 : ℝ) ^ n * Real.exp (-(2 * (n : ℝ) + 20)) := fun s => by
    refine (unifProb_exists_le _).trans ?_
    have hI_bd : ∀ I : Finset (Fin n),
        unifProb (fun ω : AliasCoins n =>
          ∑ i ∈ I, (transformedWeight a u i : ZMod P.1) =
            (((1 + 12 * n ^ 2) * t + s.val : ℕ) : ZMod P.1) ∧
          ∑ i ∈ I, transformedWeight a u i ≠ (1 + 12 * n ^ 2) * t + s.val ∧
          I ∉ ssAliasRawOut a t u P ω s) ≤ Real.exp (-(2 * (n : ℝ) + 20)) := fun I => by
      by_cases hcond : ∑ i ∈ I, (transformedWeight a u i : ZMod P.1) =
            (((1 + 12 * n ^ 2) * t + s.val : ℕ) : ZMod P.1) ∧
          ∑ i ∈ I, transformedWeight a u i ≠ (1 + 12 * n ^ 2) * t + s.val
      · have hmiss := multi_trial_miss_prob_le hn20k hP_le hEnt hGap
          (fun i => Multiplicative.ofAdd (transformedWeight a u i : ℤ))
          (fun i => (transformedWeight a u i : ZMod P.1))
          ((((1 + 12 * n ^ 2) * t + s.val : ℕ) : ZMod P.1))
          (ssIsNonzeroDisc a t u s) hlowM hGM I hcond.1 (fun F X_L X_R hdisj hsymm => by
            unfold ssIsNonzeroDisc; rw [decide_eq_true_eq]
            rw [← hsymm] at hcond
            exact mt (ss_pairDiscrepancy_eq_zero_iff_disjoint _ _ _ hdisj).mp hcond.2)
        refine (unifProb_mono fun ω hω tr => ?_).trans hmiss
        intro hmem
        exact hω.2.2 (Finset.mem_biUnion.mpr ⟨tr, Finset.mem_univ _, hmem⟩)
      · have hz : unifProb (fun ω : AliasCoins n =>
            ∑ i ∈ I, (transformedWeight a u i : ZMod P.1) =
              (((1 + 12 * n ^ 2) * t + s.val : ℕ) : ZMod P.1) ∧
            ∑ i ∈ I, transformedWeight a u i ≠ (1 + 12 * n ^ 2) * t + s.val ∧
            I ∉ ssAliasRawOut a t u P ω s) = 0 :=
          (unifProb_congr fun _ => ⟨fun h => absurd ⟨h.1, h.2.1⟩ hcond, False.elim⟩).trans
            unifProb_false
        rw [hz]; exact (Real.exp_pos _).le
    refine (Finset.sum_le_sum fun I _ => hI_bd I).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat]
  refine (Finset.sum_le_sum fun s _ => hs_bd s).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2_le_e : (2 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (2 : ℝ) ^ n ≤ (Real.exp 1) ^ n := pow_le_pow_left₀ (by norm_num) h1 n
      _ = Real.exp (n : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
  have hpoly_le : ((12 * n ^ 2 + 1 : ℕ) : ℝ) ≤ Real.exp (n : ℝ) := by
    have hcub : ((n : ℝ) ^ 3) / 6 ≤ Real.exp (n : ℝ) := by
      have := Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) 3
      norm_num [Nat.factorial] at this; exact this
    have hnR : (20000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn20k
    push_cast; nlinarith
  have hexp20 : Real.exp (-20 : ℝ) ≤ 1 / 96 := by
    have h1 : (96 : ℝ) ≤ Real.exp 20 := by
      have h10 : (11 : ℝ) ≤ Real.exp 10 := by linarith [Real.add_one_le_exp (10 : ℝ)]
      have hsq : (11 : ℝ) ^ 2 ≤ (Real.exp 10) ^ 2 := by nlinarith [Real.exp_pos (10 : ℝ)]
      have he20 : (Real.exp 10) ^ 2 = Real.exp 20 := by rw [sq, ← Real.exp_add]; norm_num
      linarith
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h1
  calc
    ((12 * n ^ 2 + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ n * Real.exp (-(2 * (n : ℝ) + 20)))
        ≤ Real.exp (n : ℝ) * (Real.exp (n : ℝ) * Real.exp (-(2 * (n : ℝ) + 20))) := by gcongr
    _ = Real.exp (-20 : ℝ) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ 1 / 96 := hexp20

end Papers.subset_sum_product_0488
