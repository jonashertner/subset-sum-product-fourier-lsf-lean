module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Papers.subset_sum_product_0488.AliasExtraction
public import Papers.subset_sum_product_0488.BoxcarBlocks
public import Papers.subset_sum_product_0488.BoxcarCertificate
public import Papers.subset_sum_product_0488.Deficiency
public import Papers.subset_sum_product_0488.FiniteProbSpace
public import Papers.subset_sum_product_0488.PrimeCollisions

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Phase 4A: Biased Alias-Extraction Core Parameters, Symmetry & Paley-Zygmund Coverage

Provides the deterministic Cert B (`beta = 14 / 37`, `K = 15`, `mu = 8802 / 100000`,
`theta = 851 / 100000`, `gamma = 36985 / 100000`, `r_T = 43112 / 1000000`) parameters,
the non-dependent finite product coin space `AliasCoins n`, balanced-split entropy bounds,
rational-cleared Subset Product discrepancy lemmas (zero integer factoring), exact `S_n`
symmetry for random flip-intersections, K-block deficiency Markov bounds, and Paley-Zygmund
modular prime bucket hitting (`mod_prime_bucket_hit_prob_ge`).
-/

public section

namespace Papers.subset_sum_product_0488

open scoped BigOperators

/-! ### Part 1: Deterministic Cert B Alias-Extraction Parameters & Coin Space -/

/-- Shared-block window size `m = floor(0.08802 * n)`. -/
noncomputable def aliasM (n : ℕ) : ℕ :=
  Nat.floor ((8802 / 100000 : ℝ) * (n : ℝ))

/-- Shared-block intersection target `s0 = floor((14 / 37) * m)`. -/
noncomputable def aliasS0 (n : ℕ) : ℕ :=
  Nat.floor ((14 / 37 : ℝ) * (aliasM n : ℝ))

/-- Inner prime bit-length `L_q = max 14 (floor(0.36985 * m))`. -/
noncomputable def aliasLq (n : ℕ) : ℕ :=
  max 14 (Nat.floor ((36985 / 100000 : ℝ) * (aliasM n : ℝ)))

/-- Outer modulus prime bit-length `L_P = max 14 (floor(0.51759 * n) + 1)`, guaranteeing
`2^(0.51759 * n) <= 2^L_P < P < 2^(L_P + 1) <= 4 * 2^(0.51759 * n)`. -/
noncomputable def aliasLp (n : ℕ) : ℕ :=
  max 14 (Nat.floor ((51759 / 100000 : ℝ) * (n : ℝ)) + 1)

/-- Number of independent Phase 4 alias-extraction trials
`T = max 1 (ceil(6500 * (n + 1)^3 * (2 * n + 20) * 2^(0.043112 * m)))`. -/
noncomputable def aliasNumTrials (n : ℕ) : ℕ :=
  max 1 (Nat.ceil (6500 * ((n : ℝ) + 1) ^ 3 * (2 * (n : ℝ) + 20) *
    (2 : ℝ) ^ ((43112 / 1000000 : ℝ) * (aliasM n : ℝ))))

/-- Balanced split size `n_L(k)` of the remaining `n - m` coordinates (eq. 5.6). -/
noncomputable def aliasSplitNL (n k : ℕ) : ℕ :=
  min (n - aliasM n) (Nat.floor (((n - aliasM n : ℕ) : ℝ) / 2 +
    (Real.logb 2 (Nat.choose (aliasM n) (aliasS0 n - k) : ℝ) -
     Real.logb 2 (Nat.choose (aliasM n) k : ℝ)) / 2))

lemma aliasLq_ge_14 (n : ℕ) : 14 ≤ aliasLq n := le_max_left _ _
lemma aliasLp_ge_14 (n : ℕ) : 14 ≤ aliasLp n := le_max_left _ _
lemma aliasNumTrials_pos (n : ℕ) : 0 < aliasNumTrials n := lt_of_lt_of_le one_pos (le_max_left _ _)
lemma aliasSplitNL_le (n k : ℕ) : aliasSplitNL n k ≤ n - aliasM n := min_le_left _ _

lemma aliasM_bounds (n : ℕ) :
    (8802 / 100000 : ℝ) * (n : ℝ) - 1 < (aliasM n : ℝ) ∧
    (aliasM n : ℝ) ≤ (8802 / 100000 : ℝ) * (n : ℝ) := by
  unfold aliasM
  exact ⟨by linarith [Nat.lt_floor_add_one ((8802 / 100000 : ℝ) * (n : ℝ))],
    Nat.floor_le (by positivity)⟩

lemma aliasS0_bounds (n : ℕ) :
    (14 / 37 : ℝ) * (aliasM n : ℝ) - 1 < (aliasS0 n : ℝ) ∧
    (aliasS0 n : ℝ) ≤ (14 / 37 : ℝ) * (aliasM n : ℝ) := by
  unfold aliasS0
  exact ⟨by linarith [Nat.lt_floor_add_one ((14 / 37 : ℝ) * (aliasM n : ℝ))],
    Nat.floor_le (by positivity)⟩

lemma aliasM_le_half (n : ℕ) : 2 * aliasM n ≤ n := by
  have h := (aliasM_bounds n).2
  have hR : ((2 * aliasM n : ℕ) : ℝ) ≤ (n : ℝ) := by
    push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
  exact_mod_cast hR

lemma aliasS0_le_aliasM (n : ℕ) : aliasS0 n ≤ aliasM n := by
  have h := (aliasS0_bounds n).2
  have hR : (aliasS0 n : ℝ) ≤ (aliasM n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (aliasM n)]
  exact_mod_cast hR

lemma two_mul_aliasS0_le_n (n : ℕ) : 2 * aliasS0 n ≤ n := by
  have h1 := (aliasS0_bounds n).2
  have h2 := (aliasM_bounds n).2
  have hR : ((2 * aliasS0 n : ℕ) : ℝ) ≤ (n : ℝ) := by
    push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
  exact_mod_cast hR

lemma fifteen_mul_aliasS0_le_half {n : ℕ} (hn : 3000 ≤ n) : 15 * aliasS0 n ≤ n / 2 := by
  have h1 := (aliasS0_bounds n).2
  have h2 := (aliasM_bounds n).2
  have hnR : (3000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hR : ((15 * aliasS0 n : ℕ) : ℝ) ≤ (n : ℝ) / 2 - 1 := by push_cast; linarith
  have hhalf : (n : ℝ) / 2 - 1 ≤ ((n / 2 : ℕ) : ℝ) := by
    have : n ≤ 2 * (n / 2) + 1 := by omega
    have : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
    linarith
  exact_mod_cast (hR.trans hhalf)

lemma aliasM_pos {n : ℕ} (hn : 20 ≤ n) : 0 < aliasM n := by
  have h := (aliasM_bounds n).1
  have hnR : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have : (0 : ℝ) < (aliasM n : ℝ) := by linarith
  exact_mod_cast this

lemma aliasLq_bounds {n : ℕ} (hn : 500 ≤ n) :
    (36985 / 100000 : ℝ) * (aliasM n : ℝ) - 1 < (aliasLq n : ℝ) ∧
    (aliasLq n : ℝ) ≤ (36985 / 100000 : ℝ) * (aliasM n : ℝ) := by
  have hm := (aliasM_bounds n).1
  have hnR : (500 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h14 : (14 : ℝ) ≤ (36985 / 100000 : ℝ) * (aliasM n : ℝ) := by linarith
  have h14N : 14 ≤ Nat.floor ((36985 / 100000 : ℝ) * (aliasM n : ℝ)) := Nat.le_floor h14
  unfold aliasLq
  rw [max_eq_right h14N]
  exact ⟨by linarith [Nat.lt_floor_add_one ((36985 / 100000 : ℝ) * (aliasM n : ℝ))],
    Nat.floor_le (by positivity)⟩

lemma aliasLp_bounds {n : ℕ} (hn : 40 ≤ n) :
    (51759 / 100000 : ℝ) * (n : ℝ) < (aliasLp n : ℝ) ∧
    (aliasLp n : ℝ) ≤ (51759 / 100000 : ℝ) * (n : ℝ) + 1 := by
  have hnR : (40 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h14 : (14 : ℝ) ≤ (51759 / 100000 : ℝ) * (n : ℝ) := by linarith
  have h14N : 14 ≤ Nat.floor ((51759 / 100000 : ℝ) * (n : ℝ)) + 1 :=
    (Nat.le_floor h14).trans (Nat.le_succ _)
  unfold aliasLp
  rw [max_eq_right h14N]
  push_cast
  exact ⟨Nat.lt_floor_add_one _,
    by linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ (51759 / 100000 : ℝ) * (n : ℝ))]⟩

lemma aliasNumTrials_ge (n : ℕ) :
    6500 * ((n : ℝ) + 1) ^ 3 * (2 * (n : ℝ) + 20) *
      (2 : ℝ) ^ ((43112 / 1000000 : ℝ) * (aliasM n : ℝ)) ≤ (aliasNumTrials n : ℝ) := by
  unfold aliasNumTrials
  rw [Nat.cast_max, Nat.cast_one]
  exact (Nat.le_ceil _).trans (le_max_right _ _)

lemma aliasNumTrials_le (n : ℕ) :
    (aliasNumTrials n : ℝ) ≤
      13000 * ((n : ℝ) + 1) ^ 3 * (2 * (n : ℝ) + 20) *
        (2 : ℝ) ^ ((43112 / 1000000 : ℝ) * (aliasM n : ℝ)) := by
  unfold aliasNumTrials
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ ((43112 / 1000000 : ℝ) * (aliasM n : ℝ)) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hge1 : (1 : ℝ) ≤ 6500 * ((n : ℝ) + 1) ^ 3 * (2 * (n : ℝ) + 20) *
      (2 : ℝ) ^ ((43112 / 1000000 : ℝ) * (aliasM n : ℝ)) := by
    have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have h2 : (20 : ℝ) ≤ 2 * (n : ℝ) + 20 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h3 : (6500 : ℝ) ≤ 6500 * ((n : ℝ) + 1) ^ 3 * (2 * (n : ℝ) + 20) := by nlinarith
    nlinarith
  have hlt := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ 6500 * ((n : ℝ) + 1) ^ 3 *
    (2 * (n : ℝ) + 20) * (2 : ℝ) ^ ((43112 / 1000000 : ℝ) * (aliasM n : ℝ)))
  rw [Nat.cast_max, Nat.cast_one]
  exact max_le (by linarith) (by linarith)

/-- Single-trial non-dependent finite coin space for Phase 4. -/
abbrev AliasTrialCoin (n : ℕ) :=
  Equiv.Perm (Fin n) × (Fin n → Bool) ×
  {p : ℕ // p ∈ dyadicPrimePool (aliasLq n)} × Fin (dyadicPrimeProd (aliasLq n))

/-- Full `T`-trial non-dependent finite coin space for Phase 4. -/
abbrev AliasCoins (n : ℕ) := Fin (aliasNumTrials n) → AliasTrialCoin n

instance instNonemptyDyadicPrimeSub (L : ℕ) :
    Nonempty {p : ℕ // p ∈ dyadicPrimePool L} :=
  ⟨⟨(dyadicPrimePool_nonempty L).choose, (dyadicPrimePool_nonempty L).choose_spec⟩⟩

instance instNonemptyAliasTrialCoin (n : ℕ) : Nonempty (AliasTrialCoin n) :=
  ⟨(1, fun _ => false, Classical.arbitrary _, ⟨0, dyadicPrimeProd_pos (aliasLq n)⟩)⟩

instance instNonemptyAliasCoins (n : ℕ) : Nonempty (AliasCoins n) :=
  ⟨fun _ => Classical.arbitrary (AliasTrialCoin n)⟩

/-- Flip subset `F subseteq Fin n` encoded by `f : Fin n -> Bool`. -/
def aliasFlipSet {n : ℕ} (f : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i => f i = true

/-- Window block `M_blk = permPrefix (aliasM n) σ`. -/
noncomputable def aliasMBlk (n : ℕ) (σ : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  permPrefix (aliasM n) σ

lemma aliasMBlk_def (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    aliasMBlk n σ = permPrefix (aliasM n) σ := by rfl

/-- Left remaining block `R_L(σ, k)` of size `aliasSplitNL n k`. -/
noncomputable def aliasRL (n : ℕ) (σ : Equiv.Perm (Fin n)) (k : ℕ) : Finset (Fin n) :=
  (Finset.univ.filter fun j : Fin n => aliasM n ≤ j.val ∧ j.val < aliasM n + aliasSplitNL n k).image
    σ

/-- Right remaining block `R_R(σ, k)` of size `(n - aliasM n) - aliasSplitNL n k`. -/
noncomputable def aliasRR (n : ℕ) (σ : Equiv.Perm (Fin n)) (k : ℕ) : Finset (Fin n) :=
  (Finset.univ.filter fun j : Fin n => aliasM n + aliasSplitNL n k ≤ j.val).image σ

/-- First half of `R_L(σ, k)` for 2-level MitM list construction. -/
noncomputable def aliasRL1 (n : ℕ) (σ : Equiv.Perm (Fin n)) (k : ℕ) : Finset (Fin n) :=
  (Finset.univ.filter fun j : Fin n =>
    aliasM n ≤ j.val ∧ j.val < aliasM n + aliasSplitNL n k / 2).image σ

/-- Second half of `R_L(σ, k)` for 2-level MitM list construction. -/
noncomputable def aliasRL2 (n : ℕ) (σ : Equiv.Perm (Fin n)) (k : ℕ) : Finset (Fin n) :=
  (Finset.univ.filter fun j : Fin n =>
    aliasM n + aliasSplitNL n k / 2 ≤ j.val ∧ j.val < aliasM n + aliasSplitNL n k).image σ

/-- First half of `R_R(σ, k)` for 2-level MitM list construction. -/
noncomputable def aliasRR1 (n : ℕ) (σ : Equiv.Perm (Fin n)) (k : ℕ) : Finset (Fin n) :=
  let nr := (n - aliasM n) - aliasSplitNL n k
  (Finset.univ.filter fun j : Fin n =>
    aliasM n + aliasSplitNL n k ≤ j.val ∧ j.val < aliasM n + aliasSplitNL n k + nr / 2).image σ

/-- Second half of `R_R(σ, k)` for 2-level MitM list construction. -/
noncomputable def aliasRR2 (n : ℕ) (σ : Equiv.Perm (Fin n)) (k : ℕ) : Finset (Fin n) :=
  let nr := (n - aliasM n) - aliasSplitNL n k
  (Finset.univ.filter fun j : Fin n =>
    aliasM n + aliasSplitNL n k + nr / 2 ≤ j.val).image σ

lemma card_range_image_perm {n a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n) (σ : Equiv.Perm (Fin n)) :
    ((Finset.univ.filter fun j : Fin n => a ≤ j.val ∧ j.val < b).image σ).card = b - a := by
  rw [Finset.card_image_of_injective _ σ.injective]
  have heq : (Finset.univ.filter fun j : Fin n => a ≤ j.val ∧ j.val < b) =
      (Finset.univ : Finset (Fin (b - a))).image
        (fun t => (⟨a + t.val, by omega⟩ : Fin n)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro ⟨h1, h2⟩
      exact ⟨⟨x.val - a, by omega⟩, Fin.ext (by dsimp; omega)⟩
    · rintro ⟨t, rfl⟩; dsimp; omega
  rw [heq, Finset.card_image_of_injective]
  · simp
  · intro x y hxy
    have hval : a + x.val = a + y.val := congrArg Fin.val hxy
    exact Fin.ext (by omega)

lemma alias_blocks_disjoint_union {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    Disjoint (aliasMBlk n σ) (aliasRL n σ k) ∧
    Disjoint (aliasMBlk n σ) (aliasRR n σ k) ∧
    Disjoint (aliasRL n σ k) (aliasRR n σ k) ∧
    aliasMBlk n σ ∪ aliasRL n σ k ∪ aliasRR n σ k = Finset.univ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x h1 h2
    unfold aliasMBlk at h1; rw [permPrefix_def] at h1
    rcases Finset.mem_image.mp h1 with ⟨j1, hj1, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨j2, hj2, heq⟩
    have := σ.injective heq; subst this
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2; omega
  · rw [Finset.disjoint_left]
    intro x h1 h2
    unfold aliasMBlk at h1; rw [permPrefix_def] at h1
    rcases Finset.mem_image.mp h1 with ⟨j1, hj1, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨j2, hj2, heq⟩
    have := σ.injective heq; subst this
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2; omega
  · rw [Finset.disjoint_left]
    intro x h1 h2
    rcases Finset.mem_image.mp h1 with ⟨j1, hj1, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨j2, hj2, heq⟩
    have := σ.injective heq; subst this
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2; omega
  · ext x
    unfold aliasMBlk aliasRL aliasRR
    rw [permPrefix_def]
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, Finset.mem_image, Finset.mem_filter,
      true_and]
    set j := σ.symm x
    have hjx : σ j = x := σ.apply_symm_apply x
    by_cases h1 : j.val < aliasM n
    · exact Or.inl (Or.inl ⟨j, h1, hjx⟩)
    · by_cases h2 : j.val < aliasM n + aliasSplitNL n k
      · exact Or.inl (Or.inr ⟨j, ⟨by omega, h2⟩, hjx⟩)
      · exact Or.inr ⟨j, by omega, hjx⟩

lemma aliasRL_split_disj_union (n : ℕ) (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    Disjoint (aliasRL1 n σ k) (aliasRL2 n σ k) ∧
    aliasRL1 n σ k ∪ aliasRL2 n σ k = aliasRL n σ k := by
  constructor
  · rw [Finset.disjoint_left]
    intro x h1 h2
    rcases Finset.mem_image.mp h1 with ⟨j1, hj1, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨j2, hj2, heq⟩
    have := σ.injective heq; subst this
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2; omega
  · ext x
    simp only [Finset.mem_union, aliasRL1, aliasRL2, aliasRL, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
      · exact ⟨j, ⟨hj.1, by omega⟩, rfl⟩
      · exact ⟨j, ⟨by omega, hj.2⟩, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      by_cases hmid : j.val < aliasM n + aliasSplitNL n k / 2
      · exact Or.inl ⟨j, ⟨hj.1, hmid⟩, rfl⟩
      · exact Or.inr ⟨j, ⟨by omega, hj.2⟩, rfl⟩

lemma aliasRR_split_disj_union (n : ℕ) (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    Disjoint (aliasRR1 n σ k) (aliasRR2 n σ k) ∧
    aliasRR1 n σ k ∪ aliasRR2 n σ k = aliasRR n σ k := by
  constructor
  · rw [Finset.disjoint_left]
    intro x h1 h2
    rcases Finset.mem_image.mp h1 with ⟨j1, hj1, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨j2, hj2, heq⟩
    have := σ.injective heq; subst this
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2; omega
  · ext x
    simp only [Finset.mem_union, aliasRR1, aliasRR2, aliasRR, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
      · exact ⟨j, hj.1, rfl⟩
      · exact ⟨j, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      by_cases hmid : j.val < aliasM n + aliasSplitNL n k + ((n - aliasM n) - aliasSplitNL n k) / 2
      · exact Or.inl ⟨j, ⟨hj, hmid⟩, rfl⟩
      · exact Or.inr ⟨j, by omega, rfl⟩

lemma alias_block_cards (n : ℕ) (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    (aliasMBlk n σ).card = aliasM n ∧
    (aliasRL n σ k).card = aliasSplitNL n k ∧
    (aliasRR n σ k).card = (n - aliasM n) - aliasSplitNL n k ∧
    (aliasRL1 n σ k).card = aliasSplitNL n k / 2 ∧
    (aliasRL2 n σ k).card = aliasSplitNL n k - aliasSplitNL n k / 2 ∧
    (aliasRR1 n σ k).card = ((n - aliasM n) - aliasSplitNL n k) / 2 ∧
    (aliasRR2 n σ k).card =
      ((n - aliasM n) - aliasSplitNL n k) - ((n - aliasM n) - aliasSplitNL n k) / 2 := by
  have hm : aliasM n ≤ n := by have := aliasM_le_half n; omega
  have hnl : aliasSplitNL n k ≤ n - aliasM n := aliasSplitNL_le n k
  have h1 : (aliasMBlk n σ).card = aliasM n := card_permPrefix hm σ
  have h2 : (aliasRL n σ k).card = aliasSplitNL n k := by
    unfold aliasRL
    rw [card_range_image_perm (by omega) (by omega) σ]; omega
  have h3 : (aliasRR n σ k).card = (n - aliasM n) - aliasSplitNL n k := by
    have hfilt : (Finset.univ.filter fun j : Fin n => aliasM n + aliasSplitNL n k ≤ j.val) =
        (Finset.univ.filter fun j : Fin n => aliasM n + aliasSplitNL n k ≤ j.val ∧ j.val < n) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_self_and]
      intro _; exact j.isLt
    unfold aliasRR; rw [hfilt, card_range_image_perm (by omega) le_rfl σ]; omega
  have h4 : (aliasRL1 n σ k).card = aliasSplitNL n k / 2 := by
    unfold aliasRL1
    rw [card_range_image_perm (by omega) (by omega) σ]; omega
  have h5 : (aliasRL2 n σ k).card = aliasSplitNL n k - aliasSplitNL n k / 2 := by
    unfold aliasRL2
    rw [card_range_image_perm (by omega) (by omega) σ]; omega
  have h6 : (aliasRR1 n σ k).card = ((n - aliasM n) - aliasSplitNL n k) / 2 := by
    unfold aliasRR1
    rw [card_range_image_perm (by omega) (by omega) σ]; omega
  have h7 : (aliasRR2 n σ k).card =
      ((n - aliasM n) - aliasSplitNL n k) - ((n - aliasM n) - aliasSplitNL n k) / 2 := by
    unfold aliasRR2; dsimp only
    set nr := (n - aliasM n) - aliasSplitNL n k
    have hfilt : (Finset.univ.filter fun j : Fin n =>
          aliasM n + aliasSplitNL n k + nr / 2 ≤ j.val) =
        (Finset.univ.filter fun j : Fin n =>
          aliasM n + aliasSplitNL n k + nr / 2 ≤ j.val ∧ j.val < n) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_self_and]
      intro _; exact j.isLt
    rw [hfilt, card_range_image_perm (by omega) le_rfl σ]; omega
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-! ### Part 2: Binary Entropy Monotonicity & Balanced Split Size Bounds -/

/-- `binEntropy2` is nondecreasing on `[0, 1 / 2]` (via `Real.binEntropy_strictMonoOn`). -/
theorem binEntropy2_mono_le_half {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / 2) :
    binEntropy2 a ≤ binEntropy2 b := by
  rw [binEntropy2_def, binEntropy2_def]
  refine div_le_div_of_nonneg_right ?_ (Real.log_pos (by norm_num)).le
  exact Real.binEntropy_strictMonoOn.monotoneOn
    ⟨ha, by linarith⟩ ⟨by linarith, by linarith⟩ hab

/-- Eventually `1 - binEntropy2 (aliasS0 n / aliasM n) <= 43112 / 1000000`. -/
theorem binEntropy2_s0_div_m_eventually_ge :
    ∃ n₀ : ℕ, 20 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      1 - binEntropy2 ((aliasS0 n : ℝ) / (aliasM n : ℝ)) ≤ 43112 / 1000000 := by
  have hcert := certB_exponents_certified.2.2.2.2.2.1
  have hlt : 1 - binEntropy2 (14 / 37 : ℝ) < 43112 / 1000000 := by
    rw [binEntropy2_def]; exact hcert
  have hcont : Continuous (fun p : ℝ => 1 - binEntropy2 p) := by
    have hfun : (fun p : ℝ => 1 - binEntropy2 p) = fun p => 1 - Real.binEntropy p / Real.log 2 :=
      funext fun p => by rw [binEntropy2_def]
    rw [hfun]
    exact continuous_const.sub (Real.binEntropy_continuous.div_const _)
  have hnhds : Set.Iio (43112 / 1000000 : ℝ) ∈ nhds (1 - binEntropy2 (14 / 37 : ℝ)) :=
    isOpen_Iio.mem_nhds hlt
  rcases Metric.mem_nhds_iff.mp (hcont.continuousAt.preimage_mem_nhds hnhds) with ⟨δ, hδ, hball⟩
  set m₀ : ℕ := max 1 (Nat.ceil (2 / δ))
  set n₀ : ℕ := max 20 (12 * (m₀ + 2))
  refine ⟨n₀, le_max_left _ _, fun n hn => ?_⟩
  have hn20 : 20 ≤ n := le_trans (le_max_left _ _) hn
  have hm_pos : (0 : ℝ) < (aliasM n : ℝ) := Nat.cast_pos.mpr (aliasM_pos hn20)
  have hm_ge : (m₀ : ℝ) ≤ (aliasM n : ℝ) := by
    have h1 := (aliasM_bounds n).1
    have h2 : (12 * (m₀ + 2) : ℕ) ≤ n := le_trans (le_max_right _ _) hn
    have h2R : 12 * ((m₀ : ℝ) + 2) ≤ (n : ℝ) := by exact_mod_cast h2
    linarith
  have hdist : dist ((aliasS0 n : ℝ) / (aliasM n : ℝ)) (14 / 37 : ℝ) < δ := by
    rw [Real.dist_eq, abs_lt]
    have hs := aliasS0_bounds n
    have h1 : (aliasS0 n : ℝ) / (aliasM n : ℝ) ≤ 14 / 37 := (div_le_iff₀ hm_pos).mpr hs.2
    have h2 : 14 / 37 - 1 / (aliasM n : ℝ) < (aliasS0 n : ℝ) / (aliasM n : ℝ) := by
      rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hm_pos]
      linarith [hs.1]
    have hm_inv : 1 / (aliasM n : ℝ) < δ := by
      have hm_gt : 2 / δ ≤ (aliasM n : ℝ) := by
        have hceil : 2 / δ ≤ (m₀ : ℝ) := by
          dsimp only [m₀]; rw [Nat.cast_max]; exact (Nat.le_ceil _).trans (le_max_right _ _)
        linarith
      rw [div_lt_iff₀ hm_pos]
      have hmul := mul_le_mul_of_nonneg_left hm_gt hδ.le
      rw [mul_div_cancel₀ _ hδ.ne'] at hmul
      linarith
    constructor <;> linarith
  exact (hball hdist).le

/-- Exact balanced-split size bounds for `aliasSplitNL n k` (`k <= aliasS0 n`, `20 <= n`). -/
theorem aliasSplitNL_size_bounds {n k : ℕ} (hn : 20 ≤ n) (hk : k ≤ aliasS0 n) :
    let m := aliasM n
    let s0 := aliasS0 n
    let nl := aliasSplitNL n k
    let nr := (n - m) - nl
    nl ≤ n / 2 ∧
    nr ≤ n / 2 + 1 ∧
    (2 : ℝ) ^ nl * (Nat.choose m k : ℝ) ≤
      2 * (2 : ℝ) ^ ((((n - m : ℕ) : ℝ) / 2) + (m : ℝ) * binEntropy2 ((14 / 37 : ℝ) / 2)) ∧
    (2 : ℝ) ^ nr * (Nat.choose m (s0 - k) : ℝ) ≤
      2 * (2 : ℝ) ^ ((((n - m : ℕ) : ℝ) / 2) + (m : ℝ) * binEntropy2 ((14 / 37 : ℝ) / 2)) ∧
    ((2 : ℝ) ^ nl * (Nat.choose m k : ℝ)) * ((2 : ℝ) ^ nr * (Nat.choose m (s0 - k) : ℝ)) ≤
      (2 : ℝ) ^ (n - m) * (2 : ℝ) ^ (2 * (m : ℝ) * binEntropy2 ((14 / 37 : ℝ) / 2)) := by
  intro m s0 nl nr
  have hm_pos : 0 < m := aliasM_pos hn
  have hsm : s0 ≤ m := aliasS0_le_aliasM n
  have hkm : k ≤ m := hk.trans hsm
  have hskm : s0 - k ≤ m := (Nat.sub_le s0 k).trans hsm
  have hm_half : 2 * m ≤ n := aliasM_le_half n
  have hch1_pos : (1 : ℝ) ≤ (Nat.choose m k : ℝ) := by exact_mod_cast Nat.choose_pos hkm
  have hch2_pos : (1 : ℝ) ≤ (Nat.choose m (s0 - k) : ℝ) := by exact_mod_cast Nat.choose_pos hskm
  have hch1_le : (Nat.choose m k : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast Nat.choose_le_two_pow m k
  have hch2_le : (Nat.choose m (s0 - k) : ℝ) ≤ (2 : ℝ) ^ m := by
    exact_mod_cast Nat.choose_le_two_pow m (s0 - k)
  have hlog1_lo : 0 ≤ Real.logb 2 (Nat.choose m k : ℝ) :=
    Real.logb_nonneg (by norm_num) hch1_pos
  have hlog2_lo : 0 ≤ Real.logb 2 (Nat.choose m (s0 - k) : ℝ) :=
    Real.logb_nonneg (by norm_num) hch2_pos
  have hlog1_hi : Real.logb 2 (Nat.choose m k : ℝ) ≤ (m : ℝ) := by
    calc Real.logb 2 (Nat.choose m k : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ m) :=
          Real.logb_le_logb_of_le (by norm_num) (by linarith) hch1_le
      _ = (m : ℝ) := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have hlog2_hi : Real.logb 2 (Nat.choose m (s0 - k) : ℝ) ≤ (m : ℝ) := by
    calc Real.logb 2 (Nat.choose m (s0 - k) : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ m) :=
          Real.logb_le_logb_of_le (by norm_num) (by linarith) hch2_le
      _ = (m : ℝ) := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  set x : ℝ := ((n - m : ℕ) : ℝ) / 2 +
    (Real.logb 2 (Nat.choose m (s0 - k) : ℝ) - Real.logb 2 (Nat.choose m k : ℝ)) / 2
  have hx_nn : 0 ≤ x := by
    dsimp only [x]
    have hnm : (m : ℝ) ≤ ((n - m : ℕ) : ℝ) := by exact_mod_cast (show m ≤ n - m by omega)
    linarith
  have hx_le_half : x ≤ (n : ℝ) / 2 := by
    dsimp only [x]
    have hnm : ((n - m : ℕ) : ℝ) + (m : ℝ) = (n : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel (by omega : m ≤ n)
    linarith
  have hx_le_nm : x ≤ ((n - m : ℕ) : ℝ) := by
    have hnm : (n : ℝ) / 2 ≤ ((n - m : ℕ) : ℝ) := by
      have : n ≤ 2 * (n - m) := by omega
      have : (n : ℝ) ≤ 2 * ((n - m : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    linarith
  have hnl_eq : nl = Nat.floor x := min_eq_right (Nat.floor_le_of_le hx_le_nm)
  have hnl_le_x : (nl : ℝ) ≤ x := by rw [hnl_eq]; exact Nat.floor_le hx_nn
  have hx_lt_nl1 : x - 1 < (nl : ℝ) := by rw [hnl_eq]; linarith [Nat.lt_floor_add_one x]
  have hnl_half : nl ≤ n / 2 := by
    have h1 : (nl : ℝ) ≤ (n : ℝ) / 2 := hnl_le_x.trans hx_le_half
    have h2 : 2 * nl ≤ n := by
      have : ((2 * nl : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
  have hnr_half : nr ≤ n / 2 + 1 := by
    have h1 : ((n - m : ℕ) : ℝ) - x ≤ (n : ℝ) / 2 := by
      dsimp only [x]
      have hnm : ((n - m : ℕ) : ℝ) + (m : ℝ) = (n : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel (by omega : m ≤ n)
      linarith
    have h2 : (nr : ℝ) < (n : ℝ) / 2 + 1 := by
      dsimp only [nr]; rw [Nat.cast_sub (aliasSplitNL_le n k)]; linarith
    have h3 : 2 * nr < n + 2 := by
      have : ((2 * nr : ℕ) : ℝ) < ((n + 2 : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
  have hent_mono : binEntropy2 ((s0 : ℝ) / (2 * (m : ℝ))) ≤ binEntropy2 ((14 / 37 : ℝ) / 2) := by
    refine binEntropy2_mono_le_half (by positivity) ?_ (by norm_num)
    have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (m : ℝ))]
    have hs := (aliasS0_bounds n).2
    linarith
  have hprod_ch : (Nat.choose m k : ℝ) * (Nat.choose m (s0 - k) : ℝ) ≤
      (2 : ℝ) ^ (2 * (m : ℝ) * binEntropy2 ((14 / 37 : ℝ) / 2)) :=
    (choose_split_prod_le hm_pos hk hsm).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith))
  have hprod_eq : ((2 : ℝ) ^ nl * (Nat.choose m k : ℝ)) *
      ((2 : ℝ) ^ nr * (Nat.choose m (s0 - k) : ℝ)) =
      (2 : ℝ) ^ (n - m) * ((Nat.choose m k : ℝ) * (Nat.choose m (s0 - k) : ℝ)) := by
    have hadd : nl + nr = n - m := Nat.add_sub_of_le (aliasSplitNL_le n k)
    calc
      ((2 : ℝ) ^ nl * (Nat.choose m k : ℝ)) * ((2 : ℝ) ^ nr * (Nat.choose m (s0 - k) : ℝ))
          = ((2 : ℝ) ^ nl * (2 : ℝ) ^ nr) *
            ((Nat.choose m k : ℝ) * (Nat.choose m (s0 - k) : ℝ)) := by ring
      _ = (2 : ℝ) ^ (nl + nr) * ((Nat.choose m k : ℝ) * (Nat.choose m (s0 - k) : ℝ)) := by
            rw [pow_add]
      _ = _ := by rw [hadd]
  have hprod_bd : ((2 : ℝ) ^ nl * (Nat.choose m k : ℝ)) *
      ((2 : ℝ) ^ nr * (Nat.choose m (s0 - k) : ℝ)) ≤
      (2 : ℝ) ^ (n - m) * (2 : ℝ) ^ (2 * (m : ℝ) * binEntropy2 ((14 / 37 : ℝ) / 2)) := by
    rw [hprod_eq]; exact mul_le_mul_of_nonneg_left hprod_ch (by positivity)
  have hlog_prod : Real.logb 2 (Nat.choose m k : ℝ) + Real.logb 2 (Nat.choose m (s0 - k) : ℝ) ≤
      2 * (m : ℝ) * binEntropy2 ((14 / 37 : ℝ) / 2) := by
    rw [← Real.logb_mul (by linarith) (by linarith)]
    calc Real.logb 2 ((Nat.choose m k : ℝ) * (Nat.choose m (s0 - k) : ℝ))
        ≤ Real.logb 2 ((2 : ℝ) ^ (2 * (m : ℝ) * binEntropy2 ((14 / 37 : ℝ) / 2))) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) hprod_ch
      _ = 2 * (m : ℝ) * binEntropy2 ((14 / 37 : ℝ) / 2) :=
          Real.logb_rpow (by norm_num) (by norm_num)
  set targetExp : ℝ := (((n - m : ℕ) : ℝ) / 2) + (m : ℝ) * binEntropy2 ((14 / 37 : ℝ) / 2)
  have hL_bd : (2 : ℝ) ^ nl * (Nat.choose m k : ℝ) ≤ 2 * (2 : ℝ) ^ targetExp := by
    have hch_rw : (Nat.choose m k : ℝ) = (2 : ℝ) ^ (Real.logb 2 (Nat.choose m k : ℝ)) :=
      (Real.rpow_logb (by norm_num) (by norm_num) (by linarith)).symm
    have hstep : (2 : ℝ) ^ nl * (Nat.choose m k : ℝ) ≤ (2 : ℝ) ^ targetExp := by
      rw [← Real.rpow_natCast, hch_rw, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      dsimp only [targetExp, x] at hnl_le_x ⊢; linarith
    have hpos : (0 : ℝ) < (2 : ℝ) ^ targetExp := Real.rpow_pos_of_pos (by norm_num) _
    linarith
  have hR_bd : (2 : ℝ) ^ nr * (Nat.choose m (s0 - k) : ℝ) ≤ 2 * (2 : ℝ) ^ targetExp := by
    have hch_rw : (Nat.choose m (s0 - k) : ℝ) =
        (2 : ℝ) ^ (Real.logb 2 (Nat.choose m (s0 - k) : ℝ)) :=
      (Real.rpow_logb (by norm_num) (by norm_num) (by linarith)).symm
    have hnr_cast : (nr : ℝ) = ((n - m : ℕ) : ℝ) - (nl : ℝ) := Nat.cast_sub (aliasSplitNL_le n k)
    have htwo : 2 * (2 : ℝ) ^ targetExp = (2 : ℝ) ^ (1 + targetExp) := by
      symm
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    rw [← Real.rpow_natCast, hch_rw, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), htwo]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    dsimp only [targetExp, x] at hx_lt_nl1 ⊢; linarith
  exact ⟨hnl_half, hnr_half, hL_bd, hR_bd, hprod_bd⟩

/-! ### Part 3: Rational-Cleared Subset Product Discrepancy Helpers (Zero Factoring!) -/

/-- Rational flipped product value `ratVal a F X = (prod_{X \ F} a_i) / (prod_{X ∩ F} a_i)`
over `ℚ` (zero integer factoring of `a_i`!). -/
def ratVal {n : ℕ} (a : Fin n → ℕ) (F X : Finset (Fin n)) : ℚ :=
  (∏ i ∈ X \ F, (a i : ℚ)) / (∏ i ∈ X ∩ F, (a i : ℚ))

/-- Rational flipped target `ratTgt a t F = t / (prod_F a_i)` over `ℚ`. -/
def ratTgt {n : ℕ} (a : Fin n → ℕ) (t : ℕ) (F : Finset (Fin n)) : ℚ :=
  (t : ℚ) / (∏ i ∈ F, (a i : ℚ))

/-- Bit-length bound on `multDiscrepancy` for ANY target `t <= prod_i a_i` (no `t < 2^b` needed!):
`|multDiscrepancy a t F μ| < 2^(2 * n * b + 1)`. -/
theorem multDiscrepancy_natAbs_lt_of_le_prod {n b : ℕ} {a : Fin n → ℕ} {t : ℕ}
    (ha : ∀ i, a i < 2 ^ b) (ht : t ≤ ∏ i : Fin n, a i)
    (F : Finset (Fin n)) {μ : Fin n → ℕ} (hμ : ∀ i, μ i ≤ 2) :
    (multDiscrepancy a t F μ).natAbs < 2 ^ (2 * n * b + 1) := by
  have h1 : ∏ i : Fin n, a i ^ (if i ∈ F then 2 - μ i else μ i) ≤ 2 ^ (2 * n * b) := by
    calc
      ∏ i : Fin n, a i ^ (if i ∈ F then 2 - μ i else μ i)
          ≤ ∏ _i : Fin n, (2 ^ b) ^ 2 := by
            refine Finset.prod_le_prod fun i _ => ?_
            have hexp : (if i ∈ F then 2 - μ i else μ i) ≤ 2 := by
              split_ifs <;> have := hμ i <;> omega
            exact (Nat.pow_le_pow_left (le_of_lt (ha i)) _).trans
              (Nat.pow_le_pow_right (by positivity) hexp)
      _ = 2 ^ (2 * n * b) := by
            simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
            congr 1; ring
  have hprod_le : ∏ i : Fin n, a i ≤ 2 ^ (n * b) := by
    calc
      ∏ i : Fin n, a i ≤ ∏ _i : Fin n, 2 ^ b := Finset.prod_le_prod fun i _ => le_of_lt (ha i)
      _ = 2 ^ (n * b) := by
            simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
            congr 1; ring
  have hF_le : ∏ i ∈ F, a i ≤ 2 ^ (n * b) := by
    calc
      ∏ i ∈ F, a i ≤ ∏ _i ∈ F, 2 ^ b := Finset.prod_le_prod fun i _ => le_of_lt (ha i)
      _ = 2 ^ (b * F.card) := by simp [← pow_mul]
      _ ≤ 2 ^ (n * b) := Nat.pow_le_pow_right (by norm_num) (by
            have hFc : F.card ≤ n := by simpa using F.card_le_univ
            nlinarith)
  have h2 : t * ∏ i ∈ F, a i ≤ 2 ^ (2 * n * b) := by
    calc
      t * ∏ i ∈ F, a i ≤ (∏ i : Fin n, a i) * ∏ i ∈ F, a i := Nat.mul_le_mul_right _ ht
      _ ≤ 2 ^ (n * b) * 2 ^ (n * b) := Nat.mul_le_mul hprod_le hF_le
      _ = 2 ^ (2 * n * b) := by rw [← pow_add]; congr 1; ring
  have hlt : 2 ^ (2 * n * b) < 2 ^ (2 * n * b + 1) :=
    Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)
  rw [multDiscrepancy_def]
  omega

/-- Exact equivalence between rational-cleared `ratVal` matching and zero `multDiscrepancy`
(for ALL subsets `X, Y : Finset (Fin n)`, disjoint or not, with ZERO factoring of `a_i` or `t`!). -/
theorem multDiscrepancy_eq_zero_iff_ratProd {n : ℕ} {a : Fin n → ℕ} (hapos : ∀ i, 0 < a i)
    (t : ℕ) (F X Y : Finset (Fin n)) :
    ratVal a F X * ratVal a F Y = ratTgt a t F ↔
      multDiscrepancy a t F (fun i => (if i ∈ X then 1 else 0) + (if i ∈ Y then 1 else 0)) = 0 := by
  classical
  have haQ : ∀ i, (0 : ℚ) < (a i : ℚ) := fun i => Nat.cast_pos.mpr (hapos i)
  have hprod_ne : ∀ S : Finset (Fin n), (∏ i ∈ S, (a i : ℚ)) ≠ 0 := fun S =>
    (Finset.prod_pos fun i _ => haQ i).ne'
  have hF_split : ∀ S : Finset (Fin n),
      (∏ i ∈ F, (a i : ℚ)) = (∏ i ∈ S ∩ F, (a i : ℚ)) * (∏ i ∈ F \ S, (a i : ℚ)) := fun S => by
    have hdisj : Disjoint (S ∩ F) (F \ S) := Finset.disjoint_left.mpr fun i h1 h2 =>
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
    rw [← Finset.prod_union hdisj]
    congr 1; ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hLHS_mul : ratVal a F X * ratVal a F Y * (∏ i ∈ F, (a i : ℚ)) ^ 2 =
      ((∏ i : Fin n, a i ^ (if i ∈ F then
        2 - ((if i ∈ X then 1 else 0) + (if i ∈ Y then 1 else 0))
        else ((if i ∈ X then 1 else 0) + (if i ∈ Y then 1 else 0))) : ℕ) : ℚ) := by
    unfold ratVal
    have h1 : (∏ i ∈ X \ F, (a i : ℚ)) / (∏ i ∈ X ∩ F, (a i : ℚ)) * (∏ i ∈ F, (a i : ℚ)) =
        (∏ i ∈ X \ F, (a i : ℚ)) * (∏ i ∈ F \ X, (a i : ℚ)) := by
      rw [hF_split X]; field_simp [hprod_ne (X ∩ F)]
    have h2 : (∏ i ∈ Y \ F, (a i : ℚ)) / (∏ i ∈ Y ∩ F, (a i : ℚ)) * (∏ i ∈ F, (a i : ℚ)) =
        (∏ i ∈ Y \ F, (a i : ℚ)) * (∏ i ∈ F \ Y, (a i : ℚ)) := by
      rw [hF_split Y]; field_simp [hprod_ne (Y ∩ F)]
    have hcomb : ((∏ i ∈ X \ F, (a i : ℚ)) / (∏ i ∈ X ∩ F, (a i : ℚ))) *
        ((∏ i ∈ Y \ F, (a i : ℚ)) / (∏ i ∈ Y ∩ F, (a i : ℚ))) * (∏ i ∈ F, (a i : ℚ)) ^ 2 =
        ((∏ i ∈ X \ F, (a i : ℚ)) * (∏ i ∈ F \ X, (a i : ℚ))) *
        ((∏ i ∈ Y \ F, (a i : ℚ)) * (∏ i ∈ F \ Y, (a i : ℚ))) := by
      rw [sq, ← h1, ← h2]; ring
    rw [hcomb, Nat.cast_prod]
    have hsd : ∀ S : Finset (Fin n),
        (∏ i ∈ S \ F, (a i : ℚ)) * (∏ i ∈ F \ S, (a i : ℚ)) =
        ∏ i : Fin n, (if i ∈ symmDiff S F then (a i : ℚ) else 1) := fun S => by
      have hdisj : Disjoint (S \ F) (F \ S) := Finset.disjoint_left.mpr fun i h1 h2 =>
        (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
      rw [← Finset.prod_union hdisj, ← Finset.symmDiff_def, Finset.prod_ite_mem, Finset.univ_inter]
    rw [hsd X, hsd Y, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Nat.cast_pow]
    by_cases hiF : i ∈ F <;> by_cases hiX : i ∈ X <;> by_cases hiY : i ∈ Y <;>
      simp [Finset.mem_symmDiff, hiF, hiX, hiY, sq]
  have hRHS_mul : ratTgt a t F * (∏ i ∈ F, (a i : ℚ)) ^ 2 =
      ((t * ∏ i ∈ F, a i : ℕ) : ℚ) := by
    unfold ratTgt
    rw [sq, Nat.cast_mul, Nat.cast_prod]
    field_simp [hprod_ne F]
  have hsq_ne : (∏ i ∈ F, (a i : ℚ)) ^ 2 ≠ 0 := pow_ne_zero 2 (hprod_ne F)
  constructor
  · intro heq
    have hmul := congrArg (· * (∏ i ∈ F, (a i : ℚ)) ^ 2) heq
    rw [hLHS_mul, hRHS_mul, Nat.cast_inj] at hmul
    rw [multDiscrepancy_def]; omega
  · intro hz
    rw [multDiscrepancy_def] at hz
    have hnat : (∏ i : Fin n, a i ^ (if i ∈ F then
        2 - ((if i ∈ X then 1 else 0) + (if i ∈ Y then 1 else 0))
        else ((if i ∈ X then 1 else 0) + (if i ∈ Y then 1 else 0)))) = t * ∏ i ∈ F, a i := by
      omega
    have hQ : ratVal a F X * ratVal a F Y * (∏ i ∈ F, (a i : ℚ)) ^ 2 =
        ratTgt a t F * (∏ i ∈ F, (a i : ℚ)) ^ 2 := by
      rw [hLHS_mul, hRHS_mul, hnat]
    exact mul_right_cancel₀ hsq_ne hQ

/-! ### Part 4: Exact Symmetry, K-Block Deficiency Markov & Paley-Zygmund Prime Bucketing -/

/-- Exact permutation-prefix deficiency bound from low half-deficiency:
for `n >= 20000`, if `permMean (d(V_{n/2})) <= (11175 / 1000000) * n`, then
`Pr_σ[d(permPrefix (aliasS0 n) σ) <= (851 / 100000) * aliasM n] >= 4 / 1000`. -/
theorem perm_s0_deficiency_prob_ge {M : Type*} [CommMonoid M] [DecidableEq M]
    {n : ℕ} (hn : 20000 ≤ n) (w : Fin n → M)
    (hlow : permMean (fun σ => monoidDeficiency w (permPrefix (n / 2) σ)) ≤
      (11175 / 1000000 : ℝ) * (n : ℝ)) :
    (4 / 1000 : ℝ) ≤
      unifProb (fun σ : Equiv.Perm (Fin n) =>
        monoidDeficiency w (permPrefix (aliasS0 n) σ) ≤
          (851 / 100000 : ℝ) * (aliasM n : ℝ)) := by
  classical
  set s0 := aliasS0 n
  set m := aliasM n
  have h15s0 : 15 * s0 ≤ n / 2 := fifteen_mul_aliasS0_le_half (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (aliasM_pos (by omega))
  have hth_pos : (0 : ℝ) < (851 / 100000 : ℝ) * (m : ℝ) := by positivity
  let blk (σ : Equiv.Perm (Fin n)) (j : Fin 15) : Finset (Fin n) :=
    (Finset.univ.filter fun k : Fin n => j.val * s0 ≤ k.val ∧ k.val < (j.val + 1) * s0).image σ
  have hblk_same : ∀ j : Fin 15,
      unifProb (fun σ : Equiv.Perm (Fin n) =>
        monoidDeficiency w (blk σ j) ≤ (851 / 100000 : ℝ) * (m : ℝ)) =
      unifProb (fun σ : Equiv.Perm (Fin n) =>
        monoidDeficiency w (permPrefix s0 σ) ≤ (851 / 100000 : ℝ) * (m : ℝ)) := fun j => by
    let S0 : Finset (Fin n) := Finset.univ.filter fun k : Fin n => k.val < s0
    let Sj : Finset (Fin n) :=
      Finset.univ.filter fun k : Fin n => j.val * s0 ≤ k.val ∧ k.val < (j.val + 1) * s0
    have hcard_eq : S0.card = Sj.card := by
      have h1 : S0.card = s0 := by
        have hc := card_permPrefix (by omega : s0 ≤ n) (1 : Equiv.Perm (Fin n))
        rw [permPrefix_def] at hc
        simpa [S0] using hc
      have h2 : Sj.card = s0 := by
        have hj_le : j.val * s0 ≤ (j.val + 1) * s0 := by
          rw [add_mul, one_mul]; exact Nat.le_add_right _ _
        have hj_lt : (j.val + 1) * s0 ≤ n := by
          have hj : j.val + 1 ≤ 15 := j.isLt
          calc (j.val + 1) * s0 ≤ 15 * s0 := Nat.mul_le_mul_right s0 hj
            _ ≤ n / 2 := h15s0
            _ ≤ n := Nat.div_le_self n 2
        have h := card_range_image_perm hj_le hj_lt (1 : Equiv.Perm (Fin n))
        simp only [Equiv.Perm.coe_one, Finset.image_id] at h
        have hsub : (j.val + 1) * s0 - j.val * s0 = s0 := by
          rw [add_mul, one_mul, Nat.add_sub_cancel_left]
        rw [hsub] at h; exact h
      exact h1.trans h2.symm
    let e1 : {k : Fin n // k ∈ Sj} ≃ {k : Fin n // k ∈ S0} :=
      Fintype.equivOfCardEq (by simp [hcard_eq])
    let e2 : {k : Fin n // k ∉ Sj} ≃ {k : Fin n // k ∉ S0} :=
      Fintype.equivOfCardEq (by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl]
        simp [hcard_eq])
    let πj : Equiv.Perm (Fin n) :=
      (Equiv.sumCompl (· ∈ Sj)).symm.trans ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ S0)))
    have hπj_img : Sj.image πj = S0 := by
      ext y
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have h : πj x = (e1 ⟨x, hx⟩).1 := by
          change (Equiv.sumCompl (· ∈ S0))
            ((Equiv.sumCongr e1 e2) ((Equiv.sumCompl (· ∈ Sj)).symm x)) = _
          simp [Equiv.sumCompl_symm_apply_of_pos hx]
        rw [h]; exact (e1 ⟨x, hx⟩).2
      · intro hy
        refine ⟨(e1.symm ⟨y, hy⟩).1, (e1.symm ⟨y, hy⟩).2, ?_⟩
        change (Equiv.sumCompl (· ∈ S0))
          ((Equiv.sumCongr e1 e2) ((Equiv.sumCompl (· ∈ Sj)).symm (e1.symm ⟨y, hy⟩).1)) = y
        simp [Equiv.sumCompl_symm_apply_of_pos (e1.symm ⟨y, hy⟩).2]
    let ePerm : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) := Equiv.mulRight πj⁻¹
    rw [← unifProb_equiv ePerm (fun σ : Equiv.Perm (Fin n) =>
      monoidDeficiency w (permPrefix s0 σ) ≤ (851 / 100000 : ℝ) * (m : ℝ))]
    refine unifProb_congr fun σ => ?_
    have hset : permPrefix s0 (σ * πj⁻¹) = blk σ j := by
      rw [permPrefix_def]
      change S0.image (σ * πj⁻¹) = Sj.image σ
      rw [← hπj_img, Finset.image_image]
      refine Finset.image_congr fun x _ => ?_
      simp
    change (monoidDeficiency w (blk σ j) ≤ _) ↔ (monoidDeficiency w (permPrefix s0 (σ * πj⁻¹)) ≤ _)
    rw [hset]
  have havg_eq :
      unifProb (fun σ : Equiv.Perm (Fin n) =>
        monoidDeficiency w (permPrefix s0 σ) ≤ (851 / 100000 : ℝ) * (m : ℝ)) =
      unifAvg (fun σ : Equiv.Perm (Fin n) =>
        (((Finset.univ : Finset (Fin 15)).filter (fun j : Fin 15 =>
          monoidDeficiency w (blk σ j) ≤ (851 / 100000 : ℝ) * (m : ℝ))).card : ℝ) / (15 : ℝ)) := by
    have hsum15 : (15 : ℝ) * unifProb (fun σ : Equiv.Perm (Fin n) =>
        monoidDeficiency w (permPrefix s0 σ) ≤ (851 / 100000 : ℝ) * (m : ℝ)) =
        ∑ j : Fin 15, unifProb (fun σ : Equiv.Perm (Fin n) =>
          monoidDeficiency w (blk σ j) ≤ (851 / 100000 : ℝ) * (m : ℝ)) := by
      simp_rw [hblk_same, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; rfl
    have hswap : ∑ j : Fin 15, unifProb (fun σ : Equiv.Perm (Fin n) =>
          monoidDeficiency w (blk σ j) ≤ (851 / 100000 : ℝ) * (m : ℝ)) =
        unifAvg (fun σ : Equiv.Perm (Fin n) =>
          (((Finset.univ : Finset (Fin 15)).filter (fun j : Fin 15 =>
            monoidDeficiency w (blk σ j) ≤ (851 / 100000 : ℝ) * (m : ℝ))).card : ℝ)) := by
      simp_rw [unifProb_eq_unifAvg]
      rw [← unifAvg_sum]
      refine congrArg unifAvg (funext fun σ => ?_)
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ => by
        by_cases h : monoidDeficiency w (blk σ j) ≤ (851 / 100000 : ℝ) * (m : ℝ) <;> simp [h]
    have hdiv : unifAvg (fun σ : Equiv.Perm (Fin n) =>
        (((Finset.univ : Finset (Fin 15)).filter (fun j : Fin 15 =>
          monoidDeficiency w (blk σ j) ≤ (851 / 100000 : ℝ) * (m : ℝ))).card : ℝ) / (15 : ℝ)) =
        (1 / 15 : ℝ) * unifAvg (fun σ : Equiv.Perm (Fin n) =>
          (((Finset.univ : Finset (Fin 15)).filter (fun j : Fin 15 =>
            monoidDeficiency w (blk σ j) ≤ (851 / 100000 : ℝ) * (m : ℝ))).card : ℝ)) := by
      rw [← unifAvg_mul_left]; refine congrArg unifAvg (funext fun _ => by ring)
    rw [hdiv, ← hswap, ← hsum15]; ring
  rw [havg_eq]
  have hpt : ∀ σ : Equiv.Perm (Fin n),
      1 - monoidDeficiency w (permPrefix (n / 2) σ) / ((15 : ℝ) * ((851 / 100000 : ℝ) * (m : ℝ))) ≤
      (((Finset.univ : Finset (Fin 15)).filter (fun j : Fin 15 =>
        monoidDeficiency w (blk σ j) ≤ (851 / 100000 : ℝ) * (m : ℝ))).card : ℝ) / (15 : ℝ) := by
    intro σ
    refine k_block_deficiency_markov (by norm_num) w (permPrefix (n / 2) σ) (blk σ) ?_ ?_ hth_pos
      le_rfl
    · intro j x hx
      rw [permPrefix_def]
      rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have hlt : k.val < n / 2 := by have := j.isLt; nlinarith
      exact Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
    · intro j1 _ j2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨k1, hk1, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨k2, hk2, heq⟩
      have := σ.injective heq; subst this
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
      have hne_val : j1.val ≠ j2.val := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne hne_val with hlt | hgt <;> nlinarith
  have havg_ge := unifAvg_le_of_pointwise hpt
  have hlin : unifAvg (fun σ : Equiv.Perm (Fin n) =>
      1 - monoidDeficiency w (permPrefix (n / 2) σ) /
        ((15 : ℝ) * ((851 / 100000 : ℝ) * (m : ℝ)))) =
      1 - permMean (fun σ => monoidDeficiency w (permPrefix (n / 2) σ)) /
        ((15 : ℝ) * ((851 / 100000 : ℝ) * (m : ℝ))) := by
    have hrew : (fun σ : Equiv.Perm (Fin n) =>
        1 - monoidDeficiency w (permPrefix (n / 2) σ) /
          ((15 : ℝ) * ((851 / 100000 : ℝ) * (m : ℝ)))) =
        fun σ => (1 : ℝ) + (-(1 / ((15 : ℝ) * ((851 / 100000 : ℝ) * (m : ℝ))))) *
          monoidDeficiency w (permPrefix (n / 2) σ) := funext fun _ => by ring
    rw [hrew, unifAvg_add, unifAvg_const, unifAvg_mul_left, unifAvg_def, permMean_def]; ring
  rw [hlin] at havg_ge
  refine le_trans ?_ havg_ge
  have hnum : permMean (fun σ => monoidDeficiency w (permPrefix (n / 2) σ)) /
      ((15 : ℝ) * ((851 / 100000 : ℝ) * (m : ℝ))) ≤
      ((11175 / 1000000 : ℝ) * (n : ℝ)) / ((15 : ℝ) * ((851 / 100000 : ℝ) * (m : ℝ))) :=
    div_le_div_of_nonneg_right hlow (by positivity)
  have hm_lb : (8802 / 100000 : ℝ) * (n : ℝ) - 1 < (m : ℝ) := (aliasM_bounds n).1
  have hnR : (20000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hratio : ((11175 / 1000000 : ℝ) * (n : ℝ)) /
      ((15 : ℝ) * ((851 / 100000 : ℝ) * (m : ℝ))) ≤ 996 / 1000 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  linarith

/-- **Exact `S_n` Symmetry for Flip-Window Intersections:**
For ANY fixed subset `I : Finset (Fin n)`, ANY property `P_good : Finset (Fin n) -> Prop`,
and `s0 <= m <= n`, over uniform `(σ, f) : Equiv.Perm (Fin n) x (Fin n -> Bool)`:
`Pr[|symmDiff I F ∩ permPrefix m σ| = s0 ∧ P_good (symmDiff I F ∩ permPrefix m σ)]`
`= (choose m s0 / 2^m) * Pr_τ[P_good (permPrefix s0 τ)]`. -/
theorem symmDiff_inter_mBlk_good_prob_eq {n m s0 : ℕ} (hsm : s0 ≤ m) (hmn : m ≤ n)
    (I : Finset (Fin n)) (P_good : Finset (Fin n) → Prop) :
    unifProb (fun p : Equiv.Perm (Fin n) × (Fin n → Bool) =>
      let S := symmDiff I (aliasFlipSet p.2) ∩ permPrefix m p.1
      S.card = s0 ∧ P_good S) =
    ((Nat.choose m s0 : ℝ) / (2 : ℝ) ^ m) *
      unifProb (fun τ : Equiv.Perm (Fin n) => P_good (permPrefix s0 τ)) := by
  classical
  let eXor : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun f i => Bool.xor (decide (i ∈ I)) (f i)
      invFun := fun f i => Bool.xor (decide (i ∈ I)) (f i)
      left_inv := fun f => funext fun i => by
        dsimp only; cases decide (i ∈ I) <;> cases f i <;> rfl
      right_inv := fun f => funext fun i => by
        dsimp only; cases decide (i ∈ I) <;> cases f i <;> rfl }
  have hflip_xor : ∀ f : Fin n → Bool,
      symmDiff I (aliasFlipSet (eXor f)) = aliasFlipSet f := fun f => by
    ext i
    simp only [Finset.mem_symmDiff, aliasFlipSet, Finset.mem_filter, Finset.mem_univ, true_and,
      eXor, Equiv.coe_fn_mk]
    by_cases hi : i ∈ I <;> cases f i <;> simp [hi]
  rw [← unifProb_equiv (Equiv.prodCongr (Equiv.refl _) eXor) (fun p : Equiv.Perm (Fin n) ×
    (Fin n → Bool) => let S := symmDiff I (aliasFlipSet p.2) ∩ permPrefix m p.1
    S.card = s0 ∧ P_good S)]
  have hstep1 : unifProb (fun p : Equiv.Perm (Fin n) × (Fin n → Bool) =>
      let S := symmDiff I (aliasFlipSet (((Equiv.refl (Equiv.Perm (Fin n))).prodCongr eXor) p).2) ∩
        permPrefix m (((Equiv.refl (Equiv.Perm (Fin n))).prodCongr eXor) p).1
      S.card = s0 ∧ P_good S) =
      unifProb (fun p : Equiv.Perm (Fin n) × (Fin n → Bool) =>
      let S := aliasFlipSet p.2 ∩ permPrefix m p.1
      S.card = s0 ∧ P_good S) :=
    unifProb_congr fun ⟨σ, f⟩ => by simp [hflip_xor]
  rw [hstep1]
  let M0 : Finset (Fin n) := Finset.univ.filter fun k : Fin n => k.val < m
  let A0 : Finset (Fin n) := Finset.univ.filter fun k : Fin n => k.val < s0
  let ePull : (Equiv.Perm (Fin n) × (Fin n → Bool)) ≃ (Equiv.Perm (Fin n) × (Fin n → Bool)) :=
    { toFun := fun p => (p.1, fun i => p.2 (p.1.symm i))
      invFun := fun p => (p.1, fun i => p.2 (p.1 i))
      left_inv := fun ⟨σ, f⟩ => Prod.ext rfl (funext fun i => by simp)
      right_inv := fun ⟨σ, f⟩ => Prod.ext rfl (funext fun i => by simp) }
  rw [← unifProb_equiv ePull (fun p : Equiv.Perm (Fin n) × (Fin n → Bool) =>
    let S := aliasFlipSet p.2 ∩ permPrefix m p.1
    S.card = s0 ∧ P_good S)]
  have hpull_eq : ∀ p : Equiv.Perm (Fin n) × (Fin n → Bool),
      aliasFlipSet (ePull p).2 ∩ permPrefix m (ePull p).1 = (aliasFlipSet p.2 ∩ M0).image p.1 := by
    intro ⟨σ, f⟩
    ext x
    rw [permPrefix_def]
    simp only [ePull, Equiv.coe_fn_mk, Finset.mem_inter, aliasFlipSet, M0,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hf, k, hk, rfl⟩
      rw [Equiv.symm_apply_apply] at hf
      exact ⟨k, ⟨hf, hk⟩, rfl⟩
    · rintro ⟨k, ⟨hf, hk⟩, rfl⟩
      exact ⟨by rwa [Equiv.symm_apply_apply], k, hk, rfl⟩
  have hstep2 : unifProb (fun p : Equiv.Perm (Fin n) × (Fin n → Bool) =>
      let S := aliasFlipSet (ePull p).2 ∩ permPrefix m (ePull p).1
      S.card = s0 ∧ P_good S) =
      unifProb (fun p : (Fin n → Bool) × Equiv.Perm (Fin n) =>
      (aliasFlipSet p.1 ∩ M0).card = s0 ∧ P_good ((aliasFlipSet p.1 ∩ M0).image p.2)) := by
    rw [← unifProb_equiv (Equiv.prodComm (Fin n → Bool) (Equiv.Perm (Fin n)))
      (fun p : Equiv.Perm (Fin n) × (Fin n → Bool) =>
        let S := aliasFlipSet (ePull p).2 ∩ permPrefix m (ePull p).1
        S.card = s0 ∧ P_good S)]
    refine unifProb_congr fun ⟨f, σ⟩ => ?_
    change ((aliasFlipSet (ePull (σ, f)).2 ∩ permPrefix m (ePull (σ, f)).1).card = s0 ∧
      P_good (aliasFlipSet (ePull (σ, f)).2 ∩ permPrefix m (ePull (σ, f)).1)) ↔
      ((aliasFlipSet f ∩ M0).card = s0 ∧ P_good ((aliasFlipSet f ∩ M0).image σ))
    rw [hpull_eq (σ, f), Finset.card_image_of_injective _ σ.injective]
  rw [hstep2, unifProb_prod (fun (f : Fin n → Bool) (σ : Equiv.Perm (Fin n)) =>
    (aliasFlipSet f ∩ M0).card = s0 ∧ P_good ((aliasFlipSet f ∩ M0).image σ))]
  have hinner : ∀ f : Fin n → Bool,
      unifProb (fun σ : Equiv.Perm (Fin n) =>
        (aliasFlipSet f ∩ M0).card = s0 ∧ P_good ((aliasFlipSet f ∩ M0).image σ)) =
      if (aliasFlipSet f ∩ M0).card = s0 then
        unifProb (fun τ : Equiv.Perm (Fin n) => P_good (permPrefix s0 τ))
      else 0 := fun f => by
    by_cases hc : (aliasFlipSet f ∩ M0).card = s0
    · simp only [hc, true_and, ↓reduceIte]
      set K := aliasFlipSet f ∩ M0
      have hA0 : A0.card = s0 := by
        have h := card_permPrefix (hsm.trans hmn) (1 : Equiv.Perm (Fin n))
        rw [permPrefix_def] at h; simpa [A0] using h
      let e1 : {k : Fin n // k ∈ K} ≃ {k : Fin n // k ∈ A0} :=
        Fintype.equivOfCardEq (by simp [hc, hA0])
      let e2 : {k : Fin n // k ∉ K} ≃ {k : Fin n // k ∉ A0} :=
        Fintype.equivOfCardEq (by
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl]; simp [hc, hA0])
      let πK : Equiv.Perm (Fin n) :=
        (Equiv.sumCompl (· ∈ K)).symm.trans ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ A0)))
      have hπK_img : K.image πK = A0 := by
        ext y
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨x, hx, rfl⟩
          have h : πK x = (e1 ⟨x, hx⟩).1 := by
            change (Equiv.sumCompl (· ∈ A0))
              ((Equiv.sumCongr e1 e2) ((Equiv.sumCompl (· ∈ K)).symm x)) = _
            simp [Equiv.sumCompl_symm_apply_of_pos hx]
          rw [h]; exact (e1 ⟨x, hx⟩).2
        · intro hy
          refine ⟨(e1.symm ⟨y, hy⟩).1, (e1.symm ⟨y, hy⟩).2, ?_⟩
          change (Equiv.sumCompl (· ∈ A0))
            ((Equiv.sumCongr e1 e2) ((Equiv.sumCompl (· ∈ K)).symm (e1.symm ⟨y, hy⟩).1)) = y
          simp [Equiv.sumCompl_symm_apply_of_pos (e1.symm ⟨y, hy⟩).2]
      rw [← unifProb_equiv (Equiv.mulRight πK⁻¹) (fun τ : Equiv.Perm (Fin n) =>
        P_good (permPrefix s0 τ))]
      refine unifProb_congr fun σ => ?_
      have hset : permPrefix s0 (σ * πK⁻¹) = K.image σ := by
        rw [permPrefix_def]; change A0.image (σ * πK⁻¹) = K.image σ
        rw [← hπK_img, Finset.image_image]
        refine Finset.image_congr fun x _ => ?_
        simp
      change P_good (K.image σ) ↔ P_good (permPrefix s0 (σ * πK⁻¹))
      rw [hset]
    · simp only [hc, false_and, ↓reduceIte]
      exact unifProb_false
  simp_rw [hinner]
  have hpull_c : unifAvg (fun f : Fin n → Bool =>
      if (aliasFlipSet f ∩ M0).card = s0 then
        unifProb (fun τ : Equiv.Perm (Fin n) => P_good (permPrefix s0 τ)) else 0) =
      unifProb (fun f : Fin n → Bool => (aliasFlipSet f ∩ M0).card = s0) *
        unifProb (fun τ : Equiv.Perm (Fin n) => P_good (permPrefix s0 τ)) := by
    rw [mul_comm, unifProb_eq_unifAvg (fun f : Fin n → Bool => (aliasFlipSet f ∩ M0).card = s0),
      ← unifAvg_mul_left]
    refine congrArg unifAvg (funext fun f => by split_ifs <;> ring)
  rw [hpull_c]
  congr 1
  let eSplit : (Fin n → Bool) ≃ ({k : Fin n // k ∈ M0} → Bool) × ({k : Fin n // k ∉ M0} → Bool) :=
    Equiv.piEquivPiSubtypeProd (fun k : Fin n => k ∈ M0) (fun _ => Bool)
  rw [← unifProb_equiv eSplit.symm (fun f : Fin n → Bool => (aliasFlipSet f ∩ M0).card = s0)]
  have hdep : unifProb (fun p : ({k : Fin n // k ∈ M0} → Bool) × ({k : Fin n // k ∉ M0} → Bool) =>
      (aliasFlipSet (eSplit.symm p) ∩ M0).card = s0) =
      unifProb (fun g : {k : Fin n // k ∈ M0} → Bool =>
        (Finset.univ.filter fun k : {k : Fin n // k ∈ M0} => g k = true).card = s0) := by
    have hcongr : unifProb
        (fun p : ({k : Fin n // k ∈ M0} → Bool) × ({k : Fin n // k ∉ M0} → Bool) =>
        (aliasFlipSet (eSplit.symm p) ∩ M0).card = s0) =
        unifProb (fun p : ({k : Fin n // k ∈ M0} → Bool) × ({k : Fin n // k ∉ M0} → Bool) =>
          (Finset.univ.filter fun k : {k : Fin n // k ∈ M0} => p.1 k = true).card = s0) := by
      refine unifProb_congr fun ⟨g, h⟩ => ?_
      have hcard_eq : (aliasFlipSet (eSplit.symm (g, h)) ∩ M0).card =
          (Finset.univ.filter fun k : {k : Fin n // k ∈ M0} => g k = true).card := by
        refine Finset.card_bij (fun x hx => ⟨x, (Finset.mem_inter.mp hx).2⟩) ?_ ?_ ?_
        · intro x hx
          rcases Finset.mem_inter.mp hx with ⟨hxF, hxM⟩
          simp only [aliasFlipSet, Finset.mem_filter, Finset.mem_univ, true_and] at hxF ⊢
          have hval : eSplit.symm (g, h) x = g ⟨x, hxM⟩ := by
            simp [eSplit, Equiv.piEquivPiSubtypeProd, hxM]
          rwa [← hval]
        · intro _ _ _ _ heq; exact congrArg Subtype.val heq
        · intro ⟨x, hxM⟩ hg
          refine ⟨x, Finset.mem_inter.mpr ⟨?_, hxM⟩, rfl⟩
          simp only [aliasFlipSet, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
          have hval : eSplit.symm (g, h) x = g ⟨x, hxM⟩ := by
            simp [eSplit, Equiv.piEquivPiSubtypeProd, hxM]
          rwa [hval]
      rw [hcard_eq]
    rw [hcongr]
    exact unifProb_prod_fst (Ω₁ := {k : Fin n // k ∈ M0} → Bool)
      (Ω₂ := {k : Fin n // k ∉ M0} → Bool)
      (fun g => (Finset.univ.filter fun k : {k : Fin n // k ∈ M0} => g k = true).card = s0)
  rw [hdep, unifProb_eq_card_div]
  have hM0_card : M0.card = m := by
    have h := card_permPrefix hmn (1 : Equiv.Perm (Fin n))
    rw [permPrefix_def] at h; simpa [M0] using h
  have hden : (Fintype.card ({k : Fin n // k ∈ M0} → Bool) : ℝ) = (2 : ℝ) ^ m := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hM0_card]; push_cast; rfl
  have hnum : ((Finset.univ.filter fun g : {k : Fin n // k ∈ M0} → Bool =>
      (Finset.univ.filter fun k : {k : Fin n // k ∈ M0} => g k = true).card = s0).card : ℝ) =
      (Nat.choose m s0 : ℝ) := by
    have hbij : (Finset.univ.filter fun g : {k : Fin n // k ∈ M0} → Bool =>
        (Finset.univ.filter fun k : {k : Fin n // k ∈ M0} => g k = true).card = s0).card =
        ((Finset.univ : Finset {k : Fin n // k ∈ M0}).powersetCard s0).card := by
      refine Finset.card_bij (fun g _ => Finset.univ.filter fun k => g k = true) ?_ ?_ ?_
      · intro g hg
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hg).2⟩
      · intro g1 _ g2 _ heq
        funext k
        have hiff : g1 k = true ↔ g2 k = true := by
          have := Finset.ext_iff.mp heq k
          simpa using this
        cases h1 : g1 k <;> cases h2 : g2 k <;> simp_all
      · intro S hS
        refine ⟨fun k => decide (k ∈ S), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
          have : (Finset.univ.filter fun k => k ∈ S) = S := by ext k; simp
          rw [this]; exact (Finset.mem_powersetCard.mp hS).2
        · ext k; simp
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_coe, hM0_card]
  rw [hnum, hden]

/-- **Paley-Zygmund Random Prime Bucket Coverage (`mod_prime_bucket_hit_prob_ge`):**
For any modulus `1 <= M_G <= 2^n`, any `L_q >= 14` with `L_q <= n`, and any subset
`D_set subseteq ZMod M_G` of cardinality `|D_set| >= 2^(L_q + 1)`, over uniform
`(q, rIdx) : {p // p ∈ dyadicPrimePool L_q} x Fin (dyadicPrimeProd L_q)`:
the probability that `q.1` and `rIdx.val % q.1` hit at least one element of `D_set` is at least
`1 / (26 * (n : ℝ)^2)`. -/
theorem mod_prime_bucket_hit_prob_ge {n M_G L_q : ℕ} [NeZero M_G]
    (hn : 1 ≤ n) (hMG : M_G ≤ 2 ^ n) (hLq : 14 ≤ L_q) (hLq_n : L_q ≤ n)
    (D_set : Finset (ZMod M_G)) (hD : 2 ^ (L_q + 1) ≤ D_set.card) :
    1 / (26 * (n : ℝ) ^ 2) ≤
      unifProb (fun p : {q : ℕ // q ∈ dyadicPrimePool L_q} × Fin (dyadicPrimeProd L_q) =>
        ∃ d ∈ D_set, d.val % p.1.1 = p.2.val % p.1.1) := by
  classical
  let _ : Nonempty (Fin (dyadicPrimeProd L_q)) := ⟨⟨0, dyadicPrimeProd_pos L_q⟩⟩
  let Z : {q : ℕ // q ∈ dyadicPrimePool L_q} × Fin (dyadicPrimeProd L_q) → ℝ := fun p =>
    ((D_set.filter fun d => d.val % p.1.1 = p.2.val % p.1.1).card : ℝ)
  have hZ_nn : ∀ p, 0 ≤ Z p := fun _ => Nat.cast_nonneg _
  have hZ_pos_iff : ∀ p, (0 < Z p) ↔ ∃ d ∈ D_set, d.val % p.1.1 = p.2.val % p.1.1 := by
    intro p; dsimp only [Z]; rw [Nat.cast_pos, Finset.card_pos]; simp [Finset.Nonempty]
  have hpz_raw := paley_zygmund_bucket_coverage Z hZ_nn
  set Ncard : ℝ :=
    (Fintype.card ({q : ℕ // q ∈ dyadicPrimePool L_q} × Fin (dyadicPrimeProd L_q)) : ℝ)
  have hpz : (unifAvg Z) ^ 2 ≤ unifProb (fun p => 0 < Z p) * unifAvg (fun p => (Z p) ^ 2) := by
    rw [unifAvg_def, unifAvg_def, unifProb_eq_card_div]
    change ((∑ p, Z p) / Ncard) ^ 2 ≤ _
    rw [div_pow, div_mul_div_comm, ← sq]
    exact div_le_div_of_nonneg_right hpz_raw (sq_nonneg _)
  have hEZ_ge : (D_set.card : ℝ) / (2 : ℝ) ^ (L_q + 1) ≤ unifAvg Z := by
    rw [unifAvg_prod (fun q rIdx => Z (q, rIdx))]
    refine (unifAvg_const _).symm.le.trans (unifAvg_le_of_pointwise fun q => ?_)
    have hQb := dyadicPrimePool_bounds hLq q.2
    have hQpos : 0 < q.1 := (dyadicPrimePool_prime q.2).pos
    have hdvd : q.1 ∣ dyadicPrimeProd L_q := dvd_dyadicPrimeProd q.2
    have hpush := unifAvg_fin_mod_dvd hQpos (dyadicPrimeProd_pos L_q) hdvd
      (fun r : Fin q.1 => ((D_set.filter fun d => d.val % q.1 = r.val).card : ℝ))
    have hrew : (fun rIdx : Fin (dyadicPrimeProd L_q) => Z (q, rIdx)) =
        fun rIdx => ((D_set.filter fun d => d.val % q.1 = rIdx.val % q.1).card : ℝ) := rfl
    rw [hrew, hpush, unifAvg_def, Fintype.card_fin]
    have hpart : ∑ r : Fin q.1, ((D_set.filter fun d => d.val % q.1 = r.val).card : ℝ) =
        (D_set.card : ℝ) := by
      rw [← Nat.cast_sum]
      congr 1
      have hfib := Finset.sum_card_fiberwise_eq_card_filter D_set (Finset.univ : Finset (Fin q.1))
        (fun d => (⟨d.val % q.1, Nat.mod_lt _ hQpos⟩ : Fin q.1))
      simp only [Finset.mem_univ, Finset.filter_true] at hfib
      rw [← hfib]
      refine Finset.sum_congr rfl fun r _ => ?_
      exact congrArg Finset.card (Finset.filter_congr fun d _ => by simp [Fin.ext_iff])
    rw [hpart]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr hQpos)
      (by exact_mod_cast hQb.2.1.le)
  have hEZ2_le : unifAvg (fun p => (Z p) ^ 2) ≤
      (D_set.card : ℝ) / (2 : ℝ) ^ L_q +
      (D_set.card : ℝ) ^ 2 * (6 * (n : ℝ) * (L_q : ℝ) / ((2 : ℝ) ^ L_q) ^ 2) := by
    rw [unifAvg_prod (fun q rIdx => (Z (q, rIdx)) ^ 2)]
    have hinner : ∀ q : {q : ℕ // q ∈ dyadicPrimePool L_q},
        unifAvg (fun rIdx : Fin (dyadicPrimeProd L_q) => (Z (q, rIdx)) ^ 2) =
        ((D_set.card : ℝ) +
          (((D_set ×ˢ D_set).filter fun ab =>
            ab.1 ≠ ab.2 ∧ (q.1 : ℤ) ∣ ((ab.1.val : ℤ) - (ab.2.val : ℤ))).card : ℝ)) /
          (q.1 : ℝ) := fun q => by
      have hQpos : 0 < q.1 := (dyadicPrimePool_prime q.2).pos
      have hdvd : q.1 ∣ dyadicPrimeProd L_q := dvd_dyadicPrimeProd q.2
      have hpush := unifAvg_fin_mod_dvd hQpos (dyadicPrimeProd_pos L_q) hdvd
        (fun r : Fin q.1 => (((D_set.filter fun d => d.val % q.1 = r.val).card : ℝ)) ^ 2)
      have hrew : (fun rIdx : Fin (dyadicPrimeProd L_q) => (Z (q, rIdx)) ^ 2) =
          fun rIdx => (((D_set.filter fun d => d.val % q.1 = rIdx.val % q.1).card : ℝ)) ^ 2 := rfl
      rw [hrew, hpush, unifAvg_def, Fintype.card_fin]
      congr 1
      have hsq_eq : ∑ r : Fin q.1, ((D_set.filter fun d => d.val % q.1 = r.val).card : ℝ) ^ 2 =
          (((D_set ×ˢ D_set).filter fun ab => ab.1.val % q.1 = ab.2.val % q.1).card : ℝ) := by
        have hnat : ∑ r : Fin q.1, (D_set.filter fun d => d.val % q.1 = r.val).card ^ 2 =
            ((D_set ×ˢ D_set).filter fun ab => ab.1.val % q.1 = ab.2.val % q.1).card := by
          have hterm : ∀ r : Fin q.1, (D_set.filter fun d => d.val % q.1 = r.val).card ^ 2 =
              ((D_set ×ˢ D_set).filter fun ab =>
                ab.1.val % q.1 = r.val ∧ ab.2.val % q.1 = r.val).card := fun r => by
            rw [sq, ← Finset.card_product]
            congr 1; ext ⟨a, b⟩; simp only [Finset.mem_product, Finset.mem_filter]; tauto
          simp_rw [hterm]
          rw [← Finset.card_biUnion]
          · congr 1; ext ⟨a, b⟩
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
              Finset.mem_product]
            constructor
            · rintro ⟨r, hab, h1, h2⟩; exact ⟨hab, h1.trans h2.symm⟩
            · rintro ⟨hab, heq⟩
              exact ⟨⟨a.val % q.1, Nat.mod_lt _ hQpos⟩, hab, rfl, heq.symm⟩
          · intro r1 _ r2 _ hne
            rw [Function.onFun, Finset.disjoint_left]
            intro ⟨a, b⟩ h1 h2
            exact hne (Fin.ext ((Finset.mem_filter.mp h1).2.1.symm.trans
              (Finset.mem_filter.mp h2).2.1))
        exact_mod_cast hnat
      rw [hsq_eq]
      have hsplit_nat : ((D_set ×ˢ D_set).filter fun ab => ab.1.val % q.1 = ab.2.val % q.1).card =
          D_set.card + ((D_set ×ˢ D_set).filter fun ab =>
            ab.1 ≠ ab.2 ∧ (q.1 : ℤ) ∣ ((ab.1.val : ℤ) - (ab.2.val : ℤ))).card := by
        have hdiag : ((D_set ×ˢ D_set).filter fun ab => ab.1 = ab.2).card = D_set.card := by
          refine Finset.card_bij (fun ab _ => ab.1) ?_ ?_ ?_
          · intro ab hab; exact (Finset.mem_product.mp (Finset.mem_filter.mp hab).1).1
          · intro ab1 h1 ab2 h2 heq
            exact Prod.ext heq ((Finset.mem_filter.mp h1).2.symm.trans
              (heq.trans (Finset.mem_filter.mp h2).2))
          · intro a ha
            exact ⟨(a, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, ha⟩, rfl⟩, rfl⟩
        rw [← hdiag, ← Finset.card_union_of_disjoint]
        · congr 1; ext ⟨a, b⟩
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product]
          have hdvd_iff : (q.1 : ℤ) ∣ ((a.val : ℤ) - (b.val : ℤ)) ↔ a.val % q.1 = b.val % q.1 := by
            rw [← Int.modEq_iff_dvd, Int.natCast_modEq_iff, Nat.ModEq, eq_comm]
          rw [hdvd_iff]
          by_cases hab : a = b <;> simp [hab]
        · rw [Finset.disjoint_left]
          intro ab h1 h2
          exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2
      exact_mod_cast hsplit_nat
    simp_rw [hinner]
    have hpt_le : ∀ q : {q : ℕ // q ∈ dyadicPrimePool L_q},
        ((D_set.card : ℝ) + (((D_set ×ˢ D_set).filter fun ab =>
          ab.1 ≠ ab.2 ∧ (q.1 : ℤ) ∣ ((ab.1.val : ℤ) - (ab.2.val : ℤ))).card : ℝ)) / (q.1 : ℝ) ≤
        (D_set.card : ℝ) / (2 : ℝ) ^ L_q +
        ((((D_set ×ˢ D_set).filter fun ab =>
          ab.1 ≠ ab.2 ∧ (q.1 : ℤ) ∣ ((ab.1.val : ℤ) - (ab.2.val : ℤ))).card : ℝ)) /
          (2 : ℝ) ^ L_q := fun q => by
      have hQb := dyadicPrimePool_bounds hLq q.2
      rw [← add_div]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hQb.1.le)
    refine (unifAvg_le_of_pointwise hpt_le).trans ?_
    rw [unifAvg_add, unifAvg_const]
    refine add_le_add le_rfl ?_
    have hdiv_pull : unifAvg (fun q : {q : ℕ // q ∈ dyadicPrimePool L_q} =>
        (((D_set ×ˢ D_set).filter fun ab =>
          ab.1 ≠ ab.2 ∧ (q.1 : ℤ) ∣ ((ab.1.val : ℤ) - (ab.2.val : ℤ))).card : ℝ) /
        (2 : ℝ) ^ L_q) =
        (1 / (2 : ℝ) ^ L_q) * ∑ ab ∈ D_set ×ˢ D_set,
          unifProb (fun q : {q : ℕ // q ∈ dyadicPrimePool L_q} =>
            ab.1 ≠ ab.2 ∧ (q.1 : ℤ) ∣ ((ab.1.val : ℤ) - (ab.2.val : ℤ))) := by
      have hrew : (fun q : {q : ℕ // q ∈ dyadicPrimePool L_q} =>
          (((D_set ×ˢ D_set).filter fun ab =>
            ab.1 ≠ ab.2 ∧ (q.1 : ℤ) ∣ ((ab.1.val : ℤ) - (ab.2.val : ℤ))).card : ℝ) /
          (2 : ℝ) ^ L_q) =
          fun q => (1 / (2 : ℝ) ^ L_q) * ∑ ab ∈ D_set ×ˢ D_set,
            if ab.1 ≠ ab.2 ∧ (q.1 : ℤ) ∣ ((ab.1.val : ℤ) - (ab.2.val : ℤ))
            then (1 : ℝ) else 0 := funext fun q => by
        rw [Finset.card_filter, Nat.cast_sum]
        simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        ring
      rw [hrew, unifAvg_mul_left, unifAvg_sum]
      congr 1; refine Finset.sum_congr rfl fun ab _ => (unifProb_eq_unifAvg _).symm
    rw [hdiv_pull]
    have hab_bd : ∀ ab ∈ D_set ×ˢ D_set,
        unifProb (fun q : {q : ℕ // q ∈ dyadicPrimePool L_q} =>
          ab.1 ≠ ab.2 ∧ (q.1 : ℤ) ∣ ((ab.1.val : ℤ) - (ab.2.val : ℤ))) ≤
        6 * (n : ℝ) * (L_q : ℝ) / (2 : ℝ) ^ L_q := fun ab _ => by
      by_cases hne : ab.1 = ab.2
      · have hz : unifProb (fun q : {q : ℕ // q ∈ dyadicPrimePool L_q} =>
            ab.1 ≠ ab.2 ∧ (q.1 : ℤ) ∣ ((ab.1.val : ℤ) - (ab.2.val : ℤ))) = 0 :=
          (unifProb_congr fun _ => ⟨fun h => absurd hne h.1, False.elim⟩).trans unifProb_false
        rw [hz]; positivity
      · have hdiff_ne : (ab.1.val : ℤ) - (ab.2.val : ℤ) ≠ 0 := by
          intro heq
          have : ab.1.val = ab.2.val := by omega
          exact hne (ZMod.val_injective M_G this)
        have hdiff_lt : ((ab.1.val : ℤ) - (ab.2.val : ℤ)).natAbs < 2 ^ n := by
          have h1 : ab.1.val < M_G := ab.1.val_lt
          have h2 : ab.2.val < M_G := ab.2.val_lt
          omega
        have hcoll := random_prime_collision_bound hLq hdiff_ne hdiff_lt
        rw [unifProb_eq_card_div, Fintype.card_coe, dyadicPrimePool_eq hLq]
        have hfilt_card : (Finset.univ.filter fun q : {q : ℕ // q ∈ primesInDyadic L_q} =>
            ab.1 ≠ ab.2 ∧ (q.1 : ℤ) ∣ ((ab.1.val : ℤ) - (ab.2.val : ℤ))).card =
            ((primesInDyadic L_q).filter fun p : ℕ =>
              (p : ℤ) ∣ ((ab.1.val : ℤ) - (ab.2.val : ℤ))).card := by
          refine Finset.card_bij (fun q _ => q.1) ?_ ?_ ?_
          · intro q hq
            exact Finset.mem_filter.mpr ⟨q.2, (Finset.mem_filter.mp hq).2.2⟩
          · intro q1 _ q2 _ heq; exact Subtype.ext heq
          · intro p hp
            rcases Finset.mem_filter.mp hp with ⟨hpD, hdvd⟩
            exact ⟨⟨p, hpD⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hdvd⟩, rfl⟩
        refine le_trans (le_of_eq ?_) hcoll
        congr 1
        exact_mod_cast hfilt_card
    calc
      (1 / (2 : ℝ) ^ L_q) * ∑ ab ∈ D_set ×ˢ D_set, _
          ≤ (1 / (2 : ℝ) ^ L_q) * ∑ _ab ∈ D_set ×ˢ D_set,
              (6 * (n : ℝ) * (L_q : ℝ) / (2 : ℝ) ^ L_q) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hab_bd) (by positivity)
      _ = (D_set.card : ℝ) ^ 2 * (6 * (n : ℝ) * (L_q : ℝ) / ((2 : ℝ) ^ L_q) ^ 2) := by
            rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul, Nat.cast_mul, ← sq]; ring
  set X : ℝ := (D_set.card : ℝ) / (2 : ℝ) ^ (L_q + 1)
  have hX_ge1 : 1 ≤ X := by
    dsimp only [X]; rw [one_le_div (by positivity)]; exact_mod_cast hD
  have hEZ2_X : unifAvg (fun p => (Z p) ^ 2) ≤ 26 * (n : ℝ) ^ 2 * X ^ 2 := by
    have h1 : (D_set.card : ℝ) / (2 : ℝ) ^ L_q = 2 * X := by
      dsimp only [X]; rw [pow_succ]; ring
    have h2 : (D_set.card : ℝ) ^ 2 * (6 * (n : ℝ) * (L_q : ℝ) / ((2 : ℝ) ^ L_q) ^ 2) =
        24 * (n : ℝ) * (L_q : ℝ) * X ^ 2 := by
      dsimp only [X]; rw [pow_succ]; ring
    rw [h1, h2] at hEZ2_le
    have hLqR : (L_q : ℝ) ≤ (n : ℝ) := by exact_mod_cast hLq_n
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
      rw [← one_pow 2]; exact pow_le_pow_left₀ (by norm_num) hnR 2
    have hX2 : X ≤ X ^ 2 := by nlinarith
    have h2X : 2 * X ≤ 2 * (n : ℝ) ^ 2 * X ^ 2 := by nlinarith
    have h24 : 24 * (n : ℝ) * (L_q : ℝ) * X ^ 2 ≤ 24 * (n : ℝ) ^ 2 * X ^ 2 := by
      have : (n : ℝ) * (L_q : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      nlinarith [sq_nonneg X]
    linarith
  have hprob_eq : unifProb (fun p => 0 < Z p) =
      unifProb (fun p : {q : ℕ // q ∈ dyadicPrimePool L_q} × Fin (dyadicPrimeProd L_q) =>
        ∃ d ∈ D_set, d.val % p.1.1 = p.2.val % p.1.1) :=
    unifProb_congr hZ_pos_iff
  rw [← hprob_eq]
  have hX2_pos : 0 < X ^ 2 := by positivity
  have h26_pos : 0 < 26 * (n : ℝ) ^ 2 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    positivity
  have hsq : X ^ 2 ≤ unifProb (fun p => 0 < Z p) * (26 * (n : ℝ) ^ 2 * X ^ 2) := by
    calc
      X ^ 2 ≤ (unifAvg Z) ^ 2 := sq_le_sq' (by linarith) hEZ_ge
      _ ≤ unifProb (fun p => 0 < Z p) * unifAvg (fun p => (Z p) ^ 2) := hpz
      _ ≤ unifProb (fun p => 0 < Z p) * (26 * (n : ℝ) ^ 2 * X ^ 2) :=
            mul_le_mul_of_nonneg_left hEZ2_X (unifProb_nonneg _)
  rw [div_le_iff₀ h26_pos]
  nlinarith

end Papers.subset_sum_product_0488
