module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.ZMod.Basic
public import Papers.subset_sum_product_0488.BoxcarBlocks
public import Papers.subset_sum_product_0488.ChecksumEstimator
public import Papers.subset_sum_product_0488.ChecksumFilter
public import Papers.subset_sum_product_0488.Deficiency
public import Papers.subset_sum_product_0488.FiniteProbSpace
public import Papers.subset_sum_product_0488.Isolation

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Phase 2 Preliminary Deficiency Search, Checksum Coin Pushforward & Exact Cancellation

Provides the building blocks that compose Phases 1-5 on a single non-dependent finite product
probability space:
1. Worst-case problem instances (`SubsetSumInstance`, `SubsetProductInstance`) and ground-truth
   decision predicates (`SubsetSumHasSolution`, `SubsetProductHasSolution`).
2. Phase 2 early-abort DP (`prelimSubsetSumDP`, `prelimSubsetProductDP`) with deterministic
   soundness, exponential work bound `prelimWork n <= C * 2^{0.488845 n}`, and high-deficiency
   completeness (`fail prob <= 1 / 48`).
3. Monotonicity of additive deficiency under MVV weight transformation
   (`additiveDeficiency_transformedWeight_le`).
4. Measure-preserving modular pushforward `castChkCoins` on `ChkCoins Q n`
   (`unifProb_castChkCoins`).
5. Exact alias cancellation and `1 / 2`-threshold decision correctness (`decisionFromEst_correct`).
-/

public section

namespace Papers.subset_sum_product_0488

open scoped BigOperators

/-! ### Part 1: Worst-Case Problem Instances & Ground-Truth Decision Predicates -/

/-- Worst-case Subset Sum instance on `n` nonnegative `b`-bit integers (`a_i < 2^b`) and
arbitrary nonnegative target `t`. -/
structure SubsetSumInstance (n b : ℕ) where
  /-- Input weight vector of `n` nonnegative `b`-bit integers. -/
  a : Fin n → ℕ
  /-- Nonnegative target sum `t`. -/
  t : ℕ
  ha : ∀ i, a i < 2 ^ b

/-- Exact ground-truth Subset Sum predicate (never inspected by the randomized decider). -/
def SubsetSumHasSolution {n b : ℕ} (inst : SubsetSumInstance n b) : Bool :=
  decide (∃ I : Finset (Fin n), ∑ i ∈ I, inst.a i = inst.t)

lemma SubsetSumHasSolution_def {n b : ℕ} (inst : SubsetSumInstance n b) :
    SubsetSumHasSolution inst = decide (∃ I : Finset (Fin n), ∑ i ∈ I, inst.a i = inst.t) := by
  rfl

/-- Worst-case Exact Subset Product instance on `n` positive `b`-bit integers (`0 < a_i < 2^b`)
and arbitrary target `t` (no factoring of `a_i` or `t`). -/
structure SubsetProductInstance (n b : ℕ) where
  /-- Input factor vector of `n` positive `b`-bit integers. -/
  a : Fin n → ℕ
  /-- Nonnegative target product `t`. -/
  t : ℕ
  hapos : ∀ i, 0 < a i
  ha : ∀ i, a i < 2 ^ b

/-- Exact ground-truth Exact Subset Product predicate (never inspected by the decider). -/
def SubsetProductHasSolution {n b : ℕ} (inst : SubsetProductInstance n b) : Bool :=
  decide (∃ I : Finset (Fin n), ∏ i ∈ I, inst.a i = inst.t)

lemma SubsetProductHasSolution_def {n b : ℕ} (inst : SubsetProductInstance n b) :
    SubsetProductHasSolution inst =
      decide (∃ I : Finset (Fin n), ∏ i ∈ I, inst.a i = inst.t) := by
  rfl

/-! ### Part 2: Phase 2 Early-Abort Preliminary Deficiency Search (DP) -/

/-- Hard support-size cap `floor(2^(0.488840 * n))` for Phase 2 preliminary DP. -/
noncomputable def prelimCap (n : ℕ) : ℕ :=
  Nat.floor ((2 : ℝ) ^ ((488840 / 1000000 : ℝ) * (n : ℝ)))

/-- Deterministic worst-case work counter for Phase 2 preliminary DP. -/
noncomputable def prelimWork (n : ℕ) : ℝ :=
  4 * ((n : ℝ) + 1) * ((prelimCap n : ℝ) + 1)

lemma prelimWork_nonneg (n : ℕ) : 0 ≤ prelimWork n := by
  unfold prelimWork; positivity

/-- Phase 2 work is deterministically `O(2^{0.488845 n})`. -/
theorem prelimWork_le_exp :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      prelimWork n ≤ C * (2 : ℝ) ^ ((488845 / 1000000 : ℝ) * (n : ℝ)) := by
  obtain ⟨Cp, hCp, hpow⟩ := pow_le_const_mul_two_rpow 1 (by norm_num : (0 : ℝ) < 5 / 1000000)
  refine ⟨8 * (Cp + 1), by positivity, fun n => ?_⟩
  unfold prelimWork prelimCap
  have hfl : (Nat.floor ((2 : ℝ) ^ ((488840 / 1000000 : ℝ) * (n : ℝ))) : ℝ) ≤
      (2 : ℝ) ^ ((488840 / 1000000 : ℝ) * (n : ℝ)) :=
    Nat.floor_le (Real.rpow_nonneg (by norm_num) _)
  have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ ((488840 / 1000000 : ℝ) * (n : ℝ)) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hn_le : (n : ℝ) + 1 ≤ (Cp + 1) * (2 : ℝ) ^ ((5 / 1000000 : ℝ) * (n : ℝ)) := by
    have h1 := hpow n
    simp only [pow_one] at h1
    have hge : (1 : ℝ) ≤ (2 : ℝ) ^ ((5 / 1000000 : ℝ) * (n : ℝ)) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    linarith
  have hexp : (2 : ℝ) ^ ((5 / 1000000 : ℝ) * (n : ℝ)) *
      (2 : ℝ) ^ ((488840 / 1000000 : ℝ) * (n : ℝ)) =
      (2 : ℝ) ^ ((488845 / 1000000 : ℝ) * (n : ℝ)) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  calc
    4 * ((n : ℝ) + 1) * ((Nat.floor ((2 : ℝ) ^ ((488840 / 1000000 : ℝ) * (n : ℝ))) : ℝ) + 1)
        ≤ 4 * ((Cp + 1) * (2 : ℝ) ^ ((5 / 1000000 : ℝ) * (n : ℝ))) *
          (2 * (2 : ℝ) ^ ((488840 / 1000000 : ℝ) * (n : ℝ))) := by gcongr; linarith
    _ = 8 * (Cp + 1) * ((2 : ℝ) ^ ((5 / 1000000 : ℝ) * (n : ℝ)) *
          (2 : ℝ) ^ ((488840 / 1000000 : ℝ) * (n : ℝ))) := by ring
    _ = 8 * (Cp + 1) * (2 : ℝ) ^ ((488845 / 1000000 : ℝ) * (n : ℝ)) := by rw [hexp]

/-- Phase 2 early-abort Subset Sum DP on random half-split `permPrefix (n / 2) σ`. -/
noncomputable def prelimSubsetSumDP {n : ℕ} (a : Fin n → ℕ) (t : ℕ)
    (σ : Equiv.Perm (Fin n)) : Option Bool :=
  let V := permPrefix (n / 2) σ
  let S₁ := additiveSupport (fun i => (a i : ℤ)) V
  let S₂ := additiveSupport (fun i => (a i : ℤ)) Vᶜ
  if S₁.card ≤ prelimCap n ∧ S₂.card ≤ prelimCap n then
    some (decide (∃ x ∈ S₁, ∃ y ∈ S₂, x + y = (t : ℤ)))
  else none

/-- Exact deterministic soundness of `prelimSubsetSumDP`: whenever it returns `some ans`,
`ans` equals the exact Subset Sum truth value. -/
theorem prelimSubsetSumDP_sound {n : ℕ} (a : Fin n → ℕ) (t : ℕ) (σ : Equiv.Perm (Fin n))
    {ans : Bool} (h : prelimSubsetSumDP a t σ = some ans) :
    ans = decide (∃ I : Finset (Fin n), ∑ i ∈ I, a i = t) := by
  classical
  unfold prelimSubsetSumDP at h
  dsimp only at h
  split_ifs at h with hcap
  · injection h with hans
    rw [← hans]
    refine decide_eq_decide.mpr ?_
    set V := permPrefix (n / 2) σ
    constructor
    · rintro ⟨x, hx, y, hy, hxy⟩
      rw [additiveSupport_def] at hx hy
      rcases Finset.mem_image.mp hx with ⟨I₁, hI₁, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨I₂, hI₂, rfl⟩
      have hdisj : Disjoint I₁ I₂ := Finset.disjoint_left.mpr fun i h1 h2 =>
        (Finset.mem_compl.mp (Finset.mem_powerset.mp hI₂ h2)) (Finset.mem_powerset.mp hI₁ h1)
      refine ⟨I₁ ∪ I₂, ?_⟩
      have hZ : ((∑ i ∈ I₁ ∪ I₂, a i : ℕ) : ℤ) = (t : ℤ) := by
        rw [Finset.sum_union hdisj, Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
        exact hxy
      exact_mod_cast hZ
    · rintro ⟨I, hI⟩
      refine ⟨∑ i ∈ I ∩ V, (a i : ℤ), ?_, ∑ i ∈ I ∩ Vᶜ, (a i : ℤ), ?_, ?_⟩
      · rw [additiveSupport_def]
        exact Finset.mem_image.mpr ⟨I ∩ V, Finset.mem_powerset.mpr Finset.inter_subset_right, rfl⟩
      · rw [additiveSupport_def]
        exact Finset.mem_image.mpr ⟨I ∩ Vᶜ, Finset.mem_powerset.mpr Finset.inter_subset_right, rfl⟩
      · have hdisj : Disjoint (I ∩ V) (I ∩ Vᶜ) := Finset.disjoint_left.mpr fun i h1 h2 =>
          (Finset.mem_compl.mp (Finset.mem_inter.mp h2).2) (Finset.mem_inter.mp h1).2
        have hunion : (I ∩ V) ∪ (I ∩ Vᶜ) = I := by
          ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
          by_cases hiV : i ∈ V <;> simp [hiV]
        rw [← Finset.sum_union hdisj, hunion, ← Nat.cast_sum, hI]

/-- High-deficiency completeness of `prelimSubsetSumDP`: for all `n >= 10^12`, if
`permMean (additiveDeficiency a (permPrefix (n / 2) σ)) > (11175 / 1000000) * n`, then
`Pr_σ[prelimSubsetSumDP a t σ = none] <= 1 / 48`. -/
theorem prelimSubsetSumDP_highDef_fail_le {n : ℕ} (hn : 1000000000000 ≤ n)
    (a : Fin n → ℕ) (t : ℕ)
    (hhigh : ¬ permMean (fun σ => additiveDeficiency (fun i => (a i : ℤ)) (permPrefix (n / 2) σ)) ≤
      (11175 / 1000000 : ℝ) * (n : ℝ)) :
    unifProb (fun σ : Equiv.Perm (Fin n) => prelimSubsetSumDP a t σ = none) ≤ 1 / 48 := by
  classical
  have hdic := subsetSum_prelim_dichotomy (by omega : 1 ≤ n) (fun i => (a i : ℤ))
    (d_thresh := 11175 / 1000000) (d_cheb := 11165 / 1000000) (by norm_num)
  have hprob := hdic.resolve_left hhigh
  have hcap_ge : (2 : ℝ) ^ (((1 : ℝ) / 2 - 11165 / 1000000) * (n : ℝ) + (1 : ℝ) / 2) ≤
      (prelimCap n : ℝ) := by
    unfold prelimCap
    have hnR : (1000000000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlt := Nat.lt_floor_add_one ((2 : ℝ) ^ ((488840 / 1000000 : ℝ) * (n : ℝ)))
    have h2_gap : (2 : ℝ) ^ (((1 : ℝ) / 2 - 11165 / 1000000) * (n : ℝ) + (1 : ℝ) / 2) + 1 ≤
        (2 : ℝ) ^ ((488840 / 1000000 : ℝ) * (n : ℝ)) := by
      have hhalf_le : (2 : ℝ) ^ (((1 : ℝ) / 2 - 11165 / 1000000) * (n : ℝ) + (1 : ℝ) / 2) ≤
          (1 / 2 : ℝ) * (2 : ℝ) ^ ((488840 / 1000000 : ℝ) * (n : ℝ)) := by
        have h12 : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
        rw [h12, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hge2 : (2 : ℝ) ≤ (2 : ℝ) ^ ((488840 / 1000000 : ℝ) * (n : ℝ)) := by
        calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
          _ ≤ (2 : ℝ) ^ ((488840 / 1000000 : ℝ) * (n : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      linarith
    linarith
  have hgood_imp : ∀ σ : Equiv.Perm (Fin n),
      (((additiveSupport (fun i => (a i : ℤ)) (permPrefix (n / 2) σ)).card : ℝ) ≤
        (2 : ℝ) ^ (((1 : ℝ) / 2 - 11165 / 1000000) * (n : ℝ) + (1 : ℝ) / 2) ∧
      ((additiveSupport (fun i => (a i : ℤ)) (permPrefix (n / 2) σ)ᶜ).card : ℝ) ≤
        (2 : ℝ) ^ (((1 : ℝ) / 2 - 11165 / 1000000) * (n : ℝ) + (1 : ℝ) / 2)) →
      prelimSubsetSumDP a t σ ≠ none := fun σ ⟨h1, h2⟩ => by
    have hc1 : (additiveSupport (fun i => (a i : ℤ)) (permPrefix (n / 2) σ)).card ≤
        prelimCap n := by
      exact_mod_cast (h1.trans hcap_ge)
    have hc2 : (additiveSupport (fun i => (a i : ℤ)) (permPrefix (n / 2) σ)ᶜ).card ≤
        prelimCap n := by
      exact_mod_cast (h2.trans hcap_ge)
    unfold prelimSubsetSumDP
    simp [hc1, hc2]
  have hcompl := unifProb_compl (fun σ : Equiv.Perm (Fin n) => prelimSubsetSumDP a t σ = none)
  have hge_ne : 1 - 2 / ((11175 / 1000000 - 11165 / 1000000 : ℝ) ^ 2 * (n : ℝ)) ≤
      unifProb (fun σ : Equiv.Perm (Fin n) => prelimSubsetSumDP a t σ ≠ none) := by
    refine hprob.trans ?_
    rw [← unifProb_eq_card_div]
    exact unifProb_mono hgood_imp
  have hbound : 2 / ((11175 / 1000000 - 11165 / 1000000 : ℝ) ^ 2 * (n : ℝ)) ≤ 1 / 48 := by
    have hnR : (1000000000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith

/-- **Key Bridge Lemma (`additiveDeficiency_transformedWeight_le`):**
Transforming Subset Sum weights `c_i = (1 + 12 * n^2) * a_i + (u_i + 1)` can ONLY INCREASE
the subset-sum support cardinality, hence can ONLY DECREASE additive deficiency! -/
theorem additiveDeficiency_transformedWeight_le {n : ℕ} (a : Fin n → ℕ)
    (u : Fin n → Fin (12 * n)) (V : Finset (Fin n)) :
    additiveDeficiency (fun i => (transformedWeight a u i : ℤ)) V ≤
      additiveDeficiency (fun i => (a i : ℤ)) V := by
  classical
  rw [additiveDeficiency_def, additiveDeficiency_def]
  have hpos_a : (0 : ℝ) < ((additiveSupport (fun i => (a i : ℤ)) V).card : ℝ) := by
    rw [Nat.cast_pos, Finset.card_pos, additiveSupport_def]
    exact ⟨0, Finset.mem_image.mpr ⟨∅, Finset.empty_mem_powerset V, by simp⟩⟩
  have hcard_le : (additiveSupport (fun i => (a i : ℤ)) V).card ≤
      (additiveSupport (fun i => (transformedWeight a u i : ℤ)) V).card := by
    set C : ℤ := ((1 + n * (12 * n) : ℕ) : ℤ)
    have hC_pos : (0 : ℕ) < 1 + n * (12 * n) := by omega
    have hsub : additiveSupport (fun i => (a i : ℤ)) V ⊆
        (additiveSupport (fun i => (transformedWeight a u i : ℤ)) V).image (fun z => z / C) := by
      intro x hx
      rw [additiveSupport_def] at hx
      rcases Finset.mem_image.mp hx with ⟨I, hIV, rfl⟩
      refine Finset.mem_image.mpr ⟨∑ i ∈ I, (transformedWeight a u i : ℤ),
        by rw [additiveSupport_def]; exact Finset.mem_image.mpr ⟨I, hIV, rfl⟩, ?_⟩
      have hdecomp : ∑ i ∈ I, transformedWeight a u i =
          (1 + n * (12 * n)) * (∑ i ∈ I, a i) + ∑ i ∈ I, valPos (u i) := by
        simp_rw [transformedWeight_def]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have hu_lt : ∑ i ∈ I, valPos (u i) < 1 + n * (12 * n) := by
        have := sum_valPos_le u I; omega
      have hdivN : (∑ i ∈ I, transformedWeight a u i) / (1 + n * (12 * n)) = ∑ i ∈ I, a i := by
        rw [hdecomp, Nat.mul_add_div hC_pos, Nat.div_eq_of_lt hu_lt, add_zero]
      rw [← Nat.cast_sum, ← Nat.cast_sum]
      dsimp only [C]
      rw [← Int.natCast_ediv, hdivN]
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hlog_le : Real.logb 2 ((additiveSupport (fun i => (a i : ℤ)) V).card : ℝ) ≤
      Real.logb 2 ((additiveSupport (fun i => (transformedWeight a u i : ℤ)) V).card : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) hpos_a (by exact_mod_cast hcard_le)
  linarith

/-- Phase 2 early-abort Exact Subset Product DP on random half-split `permPrefix (n / 2) σ`. -/
noncomputable def prelimSubsetProductDP {n : ℕ} (a : Fin n → ℕ) (t : ℕ)
    (σ : Equiv.Perm (Fin n)) : Option Bool :=
  let V := permPrefix (n / 2) σ
  let S₁ := multiplicativeSupport a V
  let S₂ := multiplicativeSupport a Vᶜ
  if S₁.card ≤ prelimCap n ∧ S₂.card ≤ prelimCap n then
    some (decide (∃ x ∈ S₁, ∃ y ∈ S₂, x * y = t))
  else none

/-- Exact deterministic soundness of `prelimSubsetProductDP`. -/
theorem prelimSubsetProductDP_sound {n : ℕ} (a : Fin n → ℕ) (t : ℕ) (σ : Equiv.Perm (Fin n))
    {ans : Bool} (h : prelimSubsetProductDP a t σ = some ans) :
    ans = decide (∃ I : Finset (Fin n), ∏ i ∈ I, a i = t) := by
  classical
  unfold prelimSubsetProductDP at h
  dsimp only at h
  split_ifs at h with hcap
  · injection h with hans
    rw [← hans]
    refine decide_eq_decide.mpr ?_
    set V := permPrefix (n / 2) σ
    constructor
    · rintro ⟨x, hx, y, hy, hxy⟩
      rcases Finset.mem_image.mp hx with ⟨I₁, hI₁, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨I₂, hI₂, rfl⟩
      have hdisj : Disjoint I₁ I₂ := Finset.disjoint_left.mpr fun i h1 h2 =>
        (Finset.mem_compl.mp (Finset.mem_powerset.mp hI₂ h2)) (Finset.mem_powerset.mp hI₁ h1)
      exact ⟨I₁ ∪ I₂, by rw [Finset.prod_union hdisj]; exact hxy⟩
    · rintro ⟨I, hI⟩
      refine ⟨∏ i ∈ I ∩ V, a i,
        Finset.mem_image.mpr ⟨I ∩ V, Finset.mem_powerset.mpr Finset.inter_subset_right, rfl⟩,
        ∏ i ∈ I ∩ Vᶜ, a i,
        Finset.mem_image.mpr ⟨I ∩ Vᶜ, Finset.mem_powerset.mpr Finset.inter_subset_right, rfl⟩, ?_⟩
      have hdisj : Disjoint (I ∩ V) (I ∩ Vᶜ) := Finset.disjoint_left.mpr fun i h1 h2 =>
        (Finset.mem_compl.mp (Finset.mem_inter.mp h2).2) (Finset.mem_inter.mp h1).2
      have hunion : (I ∩ V) ∪ (I ∩ Vᶜ) = I := by
        ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
        by_cases hiV : i ∈ V <;> simp [hiV]
      rw [← Finset.prod_union hdisj, hunion, hI]

/-- High-deficiency completeness of `prelimSubsetProductDP` (`fail prob <= 1 / 48`). -/
theorem prelimSubsetProductDP_highDef_fail_le {n : ℕ} (hn : 1000000000000 ≤ n)
    (a : Fin n → ℕ) (t : ℕ)
    (hhigh : ¬ permMean (fun σ => multiplicativeDeficiency a (permPrefix (n / 2) σ)) ≤
      (11175 / 1000000 : ℝ) * (n : ℝ)) :
    unifProb (fun σ : Equiv.Perm (Fin n) => prelimSubsetProductDP a t σ = none) ≤ 1 / 48 := by
  classical
  have hdic := subsetProduct_prelim_dichotomy (by omega : 1 ≤ n) a
    (d_thresh := 11175 / 1000000) (d_cheb := 11165 / 1000000) (by norm_num)
  have hprob := hdic.resolve_left hhigh
  have hcap_ge : (2 : ℝ) ^ (((1 : ℝ) / 2 - 11165 / 1000000) * (n : ℝ) + (1 : ℝ) / 2) ≤
      (prelimCap n : ℝ) := by
    unfold prelimCap
    have hnR : (1000000000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlt := Nat.lt_floor_add_one ((2 : ℝ) ^ ((488840 / 1000000 : ℝ) * (n : ℝ)))
    have h2_gap : (2 : ℝ) ^ (((1 : ℝ) / 2 - 11165 / 1000000) * (n : ℝ) + (1 : ℝ) / 2) + 1 ≤
        (2 : ℝ) ^ ((488840 / 1000000 : ℝ) * (n : ℝ)) := by
      have hhalf_le : (2 : ℝ) ^ (((1 : ℝ) / 2 - 11165 / 1000000) * (n : ℝ) + (1 : ℝ) / 2) ≤
          (1 / 2 : ℝ) * (2 : ℝ) ^ ((488840 / 1000000 : ℝ) * (n : ℝ)) := by
        have h12 : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
        rw [h12, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hge2 : (2 : ℝ) ≤ (2 : ℝ) ^ ((488840 / 1000000 : ℝ) * (n : ℝ)) := by
        calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
          _ ≤ (2 : ℝ) ^ ((488840 / 1000000 : ℝ) * (n : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      linarith
    linarith
  have hgood_imp : ∀ σ : Equiv.Perm (Fin n),
      (((multiplicativeSupport a (permPrefix (n / 2) σ)).card : ℝ) ≤
        (2 : ℝ) ^ (((1 : ℝ) / 2 - 11165 / 1000000) * (n : ℝ) + (1 : ℝ) / 2) ∧
      ((multiplicativeSupport a (permPrefix (n / 2) σ)ᶜ).card : ℝ) ≤
        (2 : ℝ) ^ (((1 : ℝ) / 2 - 11165 / 1000000) * (n : ℝ) + (1 : ℝ) / 2)) →
      prelimSubsetProductDP a t σ ≠ none := fun σ ⟨h1, h2⟩ => by
    have hc1 : (multiplicativeSupport a (permPrefix (n / 2) σ)).card ≤ prelimCap n := by
      exact_mod_cast (h1.trans hcap_ge)
    have hc2 : (multiplicativeSupport a (permPrefix (n / 2) σ)ᶜ).card ≤ prelimCap n := by
      exact_mod_cast (h2.trans hcap_ge)
    unfold prelimSubsetProductDP
    simp [hc1, hc2]
  have hcompl := unifProb_compl (fun σ : Equiv.Perm (Fin n) => prelimSubsetProductDP a t σ = none)
  have hge_ne : 1 - 2 / ((11175 / 1000000 - 11165 / 1000000 : ℝ) ^ 2 * (n : ℝ)) ≤
      unifProb (fun σ : Equiv.Perm (Fin n) => prelimSubsetProductDP a t σ ≠ none) := by
    refine hprob.trans ?_
    rw [← unifProb_eq_card_div]
    exact unifProb_mono hgood_imp
  have hbound : 2 / ((11175 / 1000000 - 11165 / 1000000 : ℝ) ^ 2 * (n : ℝ)) ≤ 1 / 48 := by
    have hnR : (1000000000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith

/-! ### Part 3: Measure-Preserving Modular Pushforward on `ChkCoins` -/

/-- Modular reduction map `ChkCoins Q₁ n → ChkCoins Q₂ n` whenever `Q₂ ∣ Q₁`. -/
noncomputable def castChkCoins {Q₁ Q₂ n : ℕ} (hdvd : Q₂ ∣ Q₁) (ω : ChkCoins Q₁ n) :
    ChkCoins Q₂ n :=
  (fun i => ZMod.castHom hdvd (ZMod Q₂) (ω.1 i),
   fun j i => ZMod.castHom hdvd (ZMod Q₂) (ω.2.1 j i),
   ω.2.2)

/-- Exact measure-preserving pushforward: reducing uniform `ChkCoins Q₁ n` modulo any divisor
`Q₂ ∣ Q₁` produces the exact uniform distribution on `ChkCoins Q₂ n`. -/
theorem unifProb_castChkCoins {Q₁ Q₂ n : ℕ} [NeZero Q₁] [NeZero Q₂]
    (hdvd : Q₂ ∣ Q₁) (E : ChkCoins Q₂ n → Prop) :
    unifProb (fun ω : ChkCoins Q₁ n => E (castChkCoins hdvd ω)) = unifProb E := by
  classical
  have h1 : ∀ (φ : Fin n → ZMod Q₂)
      (samp : Fin (chkNumSamples n) → Fin (Nat.factorial (chkMaxMatchBound n))),
      unifProb (fun θ : Fin (chkMaxBlockShifts n) → Fin n → ZMod Q₁ =>
        E (φ, fun j i => ZMod.castHom hdvd (ZMod Q₂) (θ j i), samp)) =
      unifProb (fun θ : Fin (chkMaxBlockShifts n) → Fin n → ZMod Q₂ => E (φ, θ, samp)) := by
    intro φ samp
    let K := chkMaxBlockShifts n
    let eQ₁ : (Fin K → Fin n → ZMod Q₁) ≃ (Fin (K * n) → ZMod Q₁) :=
      (Equiv.curry (Fin K) (Fin n) (ZMod Q₁)).symm.trans
        (Equiv.arrowCongr finProdFinEquiv (Equiv.refl (ZMod Q₁)))
    let eQ₂ : (Fin K → Fin n → ZMod Q₂) ≃ (Fin (K * n) → ZMod Q₂) :=
      (Equiv.curry (Fin K) (Fin n) (ZMod Q₂)).symm.trans
        (Equiv.arrowCongr finProdFinEquiv (Equiv.refl (ZMod Q₂)))
    rw [← unifProb_equiv eQ₁.symm, ← unifProb_equiv eQ₂.symm]
    have hcomm : (fun v : Fin (K * n) → ZMod Q₁ =>
          E (φ, fun j i => ZMod.castHom hdvd (ZMod Q₂) (eQ₁.symm v j i), samp)) =
        fun v => E (φ, eQ₂.symm (fun k => ZMod.castHom hdvd (ZMod Q₂) (v k)), samp) :=
      funext fun v => by rfl
    rw [hcomm]
    exact unifProb_pi_zmod_cast_dvd hdvd (fun w : Fin (K * n) → ZMod Q₂ => E (φ, eQ₂.symm w, samp))
  unfold castChkCoins
  rw [unifProb_prod (fun (φ : Fin n → ZMod Q₁)
    (rs : (Fin (chkMaxBlockShifts n) → Fin n → ZMod Q₁) ×
      (Fin (chkNumSamples n) → Fin (Nat.factorial (chkMaxMatchBound n)))) =>
    E (fun i => ZMod.castHom hdvd (ZMod Q₂) (φ i),
       fun j i => ZMod.castHom hdvd (ZMod Q₂) (rs.1 j i), rs.2))]
  rw [unifProb_prod (fun (φ : Fin n → ZMod Q₂)
    (rs : (Fin (chkMaxBlockShifts n) → Fin n → ZMod Q₂) ×
      (Fin (chkNumSamples n) → Fin (Nat.factorial (chkMaxMatchBound n)))) => E (φ, rs.1, rs.2))]
  have hinner : ∀ φ : Fin n → ZMod Q₂,
      unifProb (fun rs : (Fin (chkMaxBlockShifts n) → Fin n → ZMod Q₁) ×
          (Fin (chkNumSamples n) → Fin (Nat.factorial (chkMaxMatchBound n))) =>
        E (φ, fun j i => ZMod.castHom hdvd (ZMod Q₂) (rs.1 j i), rs.2)) =
      unifProb (fun rs : (Fin (chkMaxBlockShifts n) → Fin n → ZMod Q₂) ×
          (Fin (chkNumSamples n) → Fin (Nat.factorial (chkMaxMatchBound n))) =>
        E (φ, rs.1, rs.2)) := fun φ => by
    conv_lhs => rw [← unifProb_equiv (Equiv.prodComm _ _)]
    conv_rhs => rw [← unifProb_equiv (Equiv.prodComm _ _)]
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    rw [unifProb_prod (fun (samp : Fin (chkNumSamples n) → Fin (Nat.factorial (chkMaxMatchBound n)))
        (θ : Fin (chkMaxBlockShifts n) → Fin n → ZMod Q₁) =>
        E (φ, fun j i => ZMod.castHom hdvd (ZMod Q₂) (θ j i), samp)),
      unifProb_prod (fun (samp : Fin (chkNumSamples n) → Fin (Nat.factorial (chkMaxMatchBound n)))
        (θ : Fin (chkMaxBlockShifts n) → Fin n → ZMod Q₂) => E (φ, θ, samp))]
    exact congrArg unifAvg (funext fun samp => h1 φ samp)
  simp_rw [hinner]
  exact unifAvg_pi_zmod_cast_dvd hdvd (fun φ : Fin n → ZMod Q₂ =>
    unifProb (fun rs : (Fin (chkMaxBlockShifts n) → Fin n → ZMod Q₂) ×
        (Fin (chkNumSamples n) → Fin (Nat.factorial (chkMaxMatchBound n))) => E (φ, rs.1, rs.2)))

/-! ### Part 4: Exact Alias Cancellation & `1 / 2`-Threshold Decision Correctness -/

/-- Exact `1 / 2`-threshold decision rule applied to Phase 5 estimates `V_hat` and Phase 4
extracted alias sets `A_hat` (never inspects the ground-truth solution predicate). -/
noncomputable def decisionFromEst {Q n N_tgt : ℕ} (φ : Fin n → ZMod Q)
    (V_hat : Fin N_tgt → ℂ) (A_hat : Fin N_tgt → Finset (Finset (Fin n))) : Bool :=
    @decide
      (∃ s : Fin N_tgt, (1 / 2 : ℝ) < ‖V_hat s - ∑ I ∈ A_hat s, subsetPhaseChar φ I‖)
      (Classical.propDecidable _)

/-- **Exact Alias Cancellation & Threshold Decision Theorem (`decisionFromEst_correct`):**
Whenever every `A_hat s` equals the exact alias set `Bin s \ ExactSol s`, every `ExactSol s`
lies in `Bin s`, and every `V_hat s` approximates `binChecksum b φ (ρ s)` within `< 1 / 4`:
1. If every `ExactSol s = ∅` (NO-instance), `decisionFromEst` returns `false`.
2. If some `ExactSol s₀` is a singleton (isolated YES-instance), `decisionFromEst` returns
   `true`. -/
theorem decisionFromEst_correct {G : Type*} [AddCommGroup G] [DecidableEq G]
    {Q n N_tgt : ℕ} (b : Fin n → G) (ρ : Fin N_tgt → G) (φ : Fin n → ZMod Q)
    (ExactSol A_hat : Fin N_tgt → Finset (Finset (Fin n))) (V_hat : Fin N_tgt → ℂ)
    (hSub : ∀ s, ExactSol s ⊆ Finset.univ.filter fun I : Finset (Fin n) => ∑ i ∈ I, b i = ρ s)
    (hAlias : ∀ s, A_hat s =
      (Finset.univ.filter fun I : Finset (Fin n) => ∑ i ∈ I, b i = ρ s) \ ExactSol s)
    (hEst : ∀ s, ‖V_hat s - binChecksum b φ (ρ s)‖ < 1 / 4) :
    ((∀ s, ExactSol s = ∅) → decisionFromEst φ V_hat A_hat = false) ∧
    ((∃ s₀, (ExactSol s₀).card = 1) → decisionFromEst φ V_hat A_hat = true) := by
  classical
  have hcancel : ∀ s : Fin N_tgt,
      binChecksum b φ (ρ s) - ∑ I ∈ A_hat s, subsetPhaseChar φ I =
      ∑ I ∈ ExactSol s, subsetPhaseChar φ I := fun s => by
    rw [binChecksum_eq_sum_filter, hAlias s]
    set Bin := Finset.univ.filter fun I : Finset (Fin n) => ∑ i ∈ I, b i = ρ s
    have hpart : Bin = (Bin \ ExactSol s) ∪ ExactSol s :=
      (Finset.sdiff_union_of_subset (hSub s)).symm
    have hdisj : Disjoint (Bin \ ExactSol s) (ExactSol s) := Finset.sdiff_disjoint
    have hsum : ∑ I ∈ Bin, subsetPhaseChar φ I =
        (∑ I ∈ Bin \ ExactSol s, subsetPhaseChar φ I) +
        ∑ I ∈ ExactSol s, subsetPhaseChar φ I := by
      conv_lhs => rw [hpart]
      exact Finset.sum_union hdisj
    rw [hsum]; ring
  constructor
  · intro hno
    rw [decisionFromEst, @decide_eq_false_iff_not _ (Classical.propDecidable _)]
    push Not
    intro s
    have hdiff : V_hat s - ∑ I ∈ A_hat s, subsetPhaseChar φ I =
        V_hat s - binChecksum b φ (ρ s) := by
      have hc := hcancel s
      rw [hno s, Finset.sum_empty] at hc
      have heq : ∑ I ∈ A_hat s, subsetPhaseChar φ I = binChecksum b φ (ρ s) :=
        (sub_eq_zero.mp hc).symm
      rw [heq]
    rw [hdiff]
    linarith [hEst s]
  · rintro ⟨s₀, hcard1⟩
    rw [decisionFromEst, @decide_eq_true_eq _ (Classical.propDecidable _)]
    refine ⟨s₀, ?_⟩
    obtain ⟨I₀, hI₀⟩ := Finset.card_eq_one.mp hcard1
    have hsum1 : ∑ I ∈ ExactSol s₀, subsetPhaseChar φ I = subsetPhaseChar φ I₀ := by
      rw [hI₀, Finset.sum_singleton]
    have hnorm1 : ‖binChecksum b φ (ρ s₀) - ∑ I ∈ A_hat s₀, subsetPhaseChar φ I‖ = 1 := by
      rw [hcancel s₀, hsum1, norm_subsetPhaseChar]
    have htri : ‖binChecksum b φ (ρ s₀) - ∑ I ∈ A_hat s₀, subsetPhaseChar φ I‖ -
        ‖V_hat s₀ - binChecksum b φ (ρ s₀)‖ ≤
        ‖V_hat s₀ - ∑ I ∈ A_hat s₀, subsetPhaseChar φ I‖ := by
      have h1 := norm_sub_norm_le
        (binChecksum b φ (ρ s₀) - ∑ I ∈ A_hat s₀, subsetPhaseChar φ I)
        (binChecksum b φ (ρ s₀) - V_hat s₀)
      have hsub_eq : (binChecksum b φ (ρ s₀) - ∑ I ∈ A_hat s₀, subsetPhaseChar φ I) -
          (binChecksum b φ (ρ s₀) - V_hat s₀) = V_hat s₀ - ∑ I ∈ A_hat s₀, subsetPhaseChar φ I := by
        ring
      rw [hsub_eq, norm_sub_rev (binChecksum b φ (ρ s₀)) (V_hat s₀)] at h1
      exact h1
    linarith [hEst s₀]

end Papers.subset_sum_product_0488
