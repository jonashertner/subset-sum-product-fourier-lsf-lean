module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.ZMod.Basic
public import Papers.subset_sum_product_0488.AliasCore
public import Papers.subset_sum_product_0488.AliasEngine
public import Papers.subset_sum_product_0488.AliasSubsetSum
public import Papers.subset_sum_product_0488.BoxcarBlocks
public import Papers.subset_sum_product_0488.ChecksumAlgorithm
public import Papers.subset_sum_product_0488.ChecksumEstimator
public import Papers.subset_sum_product_0488.ChecksumWork
public import Papers.subset_sum_product_0488.Deficiency
public import Papers.subset_sum_product_0488.FiniteProbSpace
public import Papers.subset_sum_product_0488.Isolation
public import Papers.subset_sum_product_0488.PrelimSearch

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# End-to-End Randomized `O*(2^{0.48885 n})` Worst-Case Subset Sum Decider

Constructs the literal end-to-end randomized Subset Sum decision procedure `subsetSumDecider`
and honest every-execution operation counter `subsetSumWork` on ONE single non-dependent finite
product probability space `SubsetSumCoins n`, composing all five phases:
1. Phase 1: MVV random tie-breaking weights `u : Fin n → Fin (12 * n)`.
2. Phase 2: Early-abort preliminary deficiency DP (`prelimSubsetSumDP`, capped at `prelimCap n`).
3. Phase 3: Uniform dyadic prime modulus `P ∈ dyadicPrimePool (aliasLp n)`.
4. Phase 4: Hard-capped `T`-trial biased `beta = 14/37` alias extraction (`ssAliasAlg`).
5. Phase 5: Hard-capped Boxcar-10 Fourier checksum estimation (`checksumAlg`) and exact
   alias-cancellation `1 / 2`-threshold decision (`decisionFromEst`).

`subsetSumDecider` NEVER inspects `SubsetSumHasSolution`. Main theorems:
- `subsetSumDecider_worstCase_work`: deterministic every-execution bound `<= C * 2^{0.48885 n}`.
- `subsetSumDecider_correct_prob_ge`: every-input (both YES and NO) success probability `>= 5 / 6`.
- `endToEnd_worstCase_subsetSum_048885`: combined flagship theorem.
-/

public section

namespace Papers.subset_sum_product_0488

open scoped BigOperators

/-! ### Part 1: Single Non-Dependent Joint Product Coin Space & Decider Definition -/

instance instNeZeroDyadicPrimeProd (L : ℕ) : NeZero (dyadicPrimeProd L) :=
  ⟨(dyadicPrimeProd_pos L).ne'⟩

/-- Single non-dependent finite joint product probability space for Worst-Case Subset Sum:
`(u, σ_pre, P, ω_alias, ω_chk)`. -/
abbrev SubsetSumCoins (n : ℕ) :=
  (Fin n → Fin (12 * n)) ×
  Equiv.Perm (Fin n) ×
  {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)} ×
  AliasCoins n ×
  ChkCoins (dyadicPrimeProd (aliasLp n)) n

instance instNonemptyFin12nFun (n : ℕ) : Nonempty (Fin n → Fin (12 * n)) := by
  cases n with
  | zero => exact ⟨Fin.elim0⟩
  | succ m => exact ⟨fun _ => ⟨0, by omega⟩⟩

instance instNonemptySubsetSumCoins (n : ℕ) : Nonempty (SubsetSumCoins n) :=
  ⟨(Classical.arbitrary _, 1, Classical.arbitrary _, Classical.arbitrary _, Classical.arbitrary _)⟩

/-- Concrete randomized Subset Sum decision procedure on `SubsetSumCoins n`.
Never inspects `SubsetSumHasSolution`. -/
noncomputable def subsetSumDecider (c : ℕ) {n b : ℕ} (inst : SubsetSumInstance n b)
    (ω : SubsetSumCoins n) : Bool :=
  let u := ω.1
  let σ_pre := ω.2.1
  let P := ω.2.2.1
  let ω_alias := ω.2.2.2.1
  let ω_chk := ω.2.2.2.2
  if ∑ i : Fin n, inst.a i < inst.t then false
  else
    match prelimSubsetSumDP inst.a inst.t σ_pre with
    | some ans => ans
    | none =>
      let aliasRes := ssAliasAlg c inst.a inst.t u P ω_alias
      if aliasRes.1 then false
      else
        let hdvd : P.1 ∣ dyadicPrimeProd (aliasLp n) := dvd_dyadicPrimeProd P.2
        let ω_P : ChkCoins P.1 n := castChkCoins hdvd ω_chk
        let bMod : Fin n → ZMod P.1 := fun i => (transformedWeight inst.a u i : ZMod P.1)
        let ρMod : Fin (12 * n ^ 2 + 1) → ZMod P.1 :=
          fun s => (((1 + 12 * n ^ 2) * inst.t + s.val : ℕ) : ZMod P.1)
        let chkRes := checksumAlg (groupSplitZMod P.1) bMod ρMod ω_P
        if chkRes.1 then false
        else decisionFromEst ω_P.1 chkRes.2 aliasRes.2

/-- Honest non-negative every-execution work counter for `subsetSumDecider`:
charges Phase 1 weight setup, Phase 2 preliminary DP, Phase 4 alias extraction, Phase 5 Boxcar-10
Fourier checksum estimation, and final exact alias-cancellation + `1 / 2`-threshold decision. -/
noncomputable def subsetSumWork (c : ℕ) {n b : ℕ} (inst : SubsetSumInstance n b)
    (ω : SubsetSumCoins n) : ℝ :=
  let u := ω.1
  let P := ω.2.2.1
  let ω_alias := ω.2.2.2.1
  let ω_chk := ω.2.2.2.2
  let hdvd : P.1 ∣ dyadicPrimeProd (aliasLp n) := dvd_dyadicPrimeProd P.2
  let ω_P : ChkCoins P.1 n := castChkCoins hdvd ω_chk
  let bMod : Fin n → ZMod P.1 := fun i => (transformedWeight inst.a u i : ZMod P.1)
  let aliasRes := ssAliasAlg c inst.a inst.t u P ω_alias
  ((n : ℝ) + 1) +
  prelimWork n +
  ssAliasWork c inst.a inst.t u P ω_alias +
  checksumWork (groupSplitZMod P.1) bMod (12 * n ^ 2 + 1) ω_P +
  ((12 * (n : ℝ) ^ 2 + 1) +
    ∑ s : Fin (12 * n ^ 2 + 1), ((n : ℝ) + 1) * ((aliasRes.2 s).card : ℝ))

lemma subsetSumWork_nonneg (c : ℕ) {n b : ℕ} (inst : SubsetSumInstance n b)
    (ω : SubsetSumCoins n) : 0 ≤ subsetSumWork c inst ω := by
  unfold subsetSumWork
  dsimp only
  have h1 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  have h2 : 0 ≤ prelimWork n := prelimWork_nonneg n
  have h3 : 0 ≤ ssAliasWork c inst.a inst.t ω.1 ω.2.2.1 ω.2.2.2.1 :=
    ssAliasWork_nonneg c inst.a inst.t ω.1 ω.2.2.1 ω.2.2.2.1
  have h4 : 0 ≤ checksumWork (groupSplitZMod ω.2.2.1.1)
      (fun i => (transformedWeight inst.a ω.1 i : ZMod ω.2.2.1.1))
      (12 * n ^ 2 + 1) (castChkCoins (dvd_dyadicPrimeProd ω.2.2.1.2) ω.2.2.2.2) :=
    checksumWork_nonneg _ _ _ _
  have h5 : (0 : ℝ) ≤ 12 * (n : ℝ) ^ 2 + 1 +
      ∑ s : Fin (12 * n ^ 2 + 1),
        ((n : ℝ) + 1) * (((ssAliasAlg c inst.a inst.t ω.1 ω.2.2.1 ω.2.2.2.1).2 s).card : ℝ) :=
    add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
  linarith

/-! ### Part 2: Deterministic Every-Execution Worst-Case Work Bound -/

/-- **Every-Execution Worst-Case Work Bound for Subset Sum (`O*(2^{0.48885 n})`):**
For every `c : ℕ`, there exists `C > 0` such that for all `n >= 500`, all `b`, every worst-case
instance `inst : SubsetSumInstance n b`, and EVERY random coin tuple `ω : SubsetSumCoins n`,
`subsetSumWork c inst ω <= C * 2 ^ ((48885 / 100000) * n)`. -/
theorem subsetSumDecider_worstCase_work (c : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n b : ℕ}, 500 ≤ n →
      ∀ (inst : SubsetSumInstance n b) (ω : SubsetSumCoins n),
        subsetSumWork c inst ω ≤ C * (2 : ℝ) ^ ((48885 / 100000 : ℝ) * (n : ℝ)) := by
  obtain ⟨C_pre, hC_pre, hpre⟩ := prelimWork_le_exp
  obtain ⟨C_al, hC_al, hal⟩ := aliasWorkCap_le_exp c
  obtain ⟨C_chk, hC_chk, hchk⟩ := chkWorkCap_le_exp
  obtain ⟨C_poly, hC_poly, hpoly⟩ := pow_le_const_mul_two_rpow 2
    (by norm_num : (0 : ℝ) < 48885 / 100000)
  refine ⟨15 * C_poly + C_pre + 2 * C_al + C_chk, by positivity, fun {n b} hn inst ω => ?_⟩
  have h1_le : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hpow_mono1 : (2 : ℝ) ^ ((488845 / 1000000 : ℝ) * (n : ℝ)) ≤
      (2 : ℝ) ^ ((48885 / 100000 : ℝ) * (n : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hpow_mono2 : (2 : ℝ) ^ ((48884 / 100000 : ℝ) * (n : ℝ)) ≤
      (2 : ℝ) ^ ((48885 / 100000 : ℝ) * (n : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hbase_le : ((n : ℝ) + 1) + (12 * (n : ℝ) ^ 2 + 1) ≤
      15 * C_poly * (2 : ℝ) ^ ((48885 / 100000 : ℝ) * (n : ℝ)) := by
    have hsq : ((n : ℝ) + 1) + (12 * (n : ℝ) ^ 2 + 1) ≤ 15 * (n : ℝ) ^ 2 := by nlinarith
    have hp := hpoly n
    nlinarith
  have hpre_le : prelimWork n ≤ C_pre * (2 : ℝ) ^ ((48885 / 100000 : ℝ) * (n : ℝ)) :=
    (hpre n).trans (mul_le_mul_of_nonneg_left hpow_mono1 hC_pre.le)
  have hal_le : aliasWorkCap c n ≤ C_al * (2 : ℝ) ^ ((48885 / 100000 : ℝ) * (n : ℝ)) :=
    (hal n hn).trans (mul_le_mul_of_nonneg_left hpow_mono1 hC_al.le)
  have hchk_le : chkWorkCap n (12 * n ^ 2 + 1) ≤
      C_chk * (2 : ℝ) ^ ((48885 / 100000 : ℝ) * (n : ℝ)) :=
    (hchk n (12 * n ^ 2 + 1) le_rfl).trans (mul_le_mul_of_nonneg_left hpow_mono2 hC_chk.le)
  unfold subsetSumWork
  dsimp only
  have hss_w := ssAliasWork_le_cap c inst.a inst.t ω.1 ω.2.2.1 ω.2.2.2.1
  have hchk_w := checksumWork_le_cap (groupSplitZMod ω.2.2.1.1)
    (fun i => (transformedWeight inst.a ω.1 i : ZMod ω.2.2.1.1))
    (12 * n ^ 2 + 1) (castChkCoins (dvd_dyadicPrimeProd ω.2.2.1.2) ω.2.2.2.2)
  have hcard_w := ssAliasAlg_card_sum_le_cap c inst.a inst.t ω.1 ω.2.2.1 ω.2.2.2.1
  linarith

/-! ### Part 3: Helper Probability Bounds on `SubsetSumCoins n` -/

private lemma ss_badIso_prob_le {n b : ℕ} (hn : 1 ≤ n) (inst : SubsetSumInstance n b) :
    unifProb (fun ω : SubsetSumCoins n =>
      SubsetSumHasSolution inst = true ∧
      ¬ hasUniqueMin valPos
          (Finset.univ.filter fun x : Fin n → Bool =>
            ∑ i ∈ boolEquivFinset n x, inst.a i = inst.t) ω.1) ≤ 1 / 12 := by
  classical
  rw [unifProb_prod_fst (Ω₁ := Fin n → Fin (12 * n)) (fun u =>
    SubsetSumHasSolution inst = true ∧
    ¬ hasUniqueMin valPos
        (Finset.univ.filter fun x : Fin n → Bool =>
          ∑ i ∈ boolEquivFinset n x, inst.a i = inst.t) u)]
  by_cases hsol : SubsetSumHasSolution inst = true
  · have hF : (Finset.univ.filter fun x : Fin n → Bool =>
        ∑ i ∈ boolEquivFinset n x, inst.a i = inst.t).Nonempty := by
      rw [SubsetSumHasSolution_def, decide_eq_true_eq] at hsol
      rcases hsol with ⟨I, hI⟩
      refine ⟨(boolEquivFinset n).symm I, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      rw [(boolEquivFinset n).apply_symm_apply I]; exact hI
    have hmvv := mvv_isolation_prob_twelve_n (n := n) (W := 12 * n) (by omega) le_rfl
      valPos_injective hF
    have hprob_eq : unifProb (fun u : Fin n → Fin (12 * n) =>
        hasUniqueMin valPos (Finset.univ.filter fun x : Fin n → Bool =>
          ∑ i ∈ boolEquivFinset n x, inst.a i = inst.t) u) =
        (((Finset.univ : Finset (Fin n → Fin (12 * n))).filter (hasUniqueMin valPos
          (Finset.univ.filter fun x : Fin n → Bool =>
            ∑ i ∈ boolEquivFinset n x, inst.a i = inst.t))).card : ℝ) /
          ((12 * n : ℕ) : ℝ) ^ n := by
      rw [unifProb_eq_card_div, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
    have hcompl := unifProb_compl (fun u : Fin n → Fin (12 * n) =>
      hasUniqueMin valPos (Finset.univ.filter fun x : Fin n → Bool =>
        ∑ i ∈ boolEquivFinset n x, inst.a i = inst.t) u)
    have hsub : unifProb (fun u : Fin n → Fin (12 * n) =>
        SubsetSumHasSolution inst = true ∧
        ¬ hasUniqueMin valPos (Finset.univ.filter fun x : Fin n → Bool =>
          ∑ i ∈ boolEquivFinset n x, inst.a i = inst.t) u) ≤
        unifProb (fun u : Fin n → Fin (12 * n) =>
          ¬ hasUniqueMin valPos (Finset.univ.filter fun x : Fin n → Bool =>
            ∑ i ∈ boolEquivFinset n x, inst.a i = inst.t) u) :=
      unifProb_mono fun _ h => h.2
    linarith
  · have hz : unifProb (fun u : Fin n → Fin (12 * n) =>
        SubsetSumHasSolution inst = true ∧
        ¬ hasUniqueMin valPos (Finset.univ.filter fun x : Fin n → Bool =>
          ∑ i ∈ boolEquivFinset n x, inst.a i = inst.t) u) = 0 :=
      (unifProb_congr fun _ => ⟨fun h => absurd h.1 hsol, False.elim⟩).trans unifProb_false
    rw [hz]; norm_num

private lemma ss_lowDef_transformed {n : ℕ} (a : Fin n → ℕ) (u : Fin n → Fin (12 * n))
    (hlow : permMean (fun σ => additiveDeficiency (fun i => (a i : ℤ)) (permPrefix (n / 2) σ)) ≤
      (11175 / 1000000 : ℝ) * (n : ℝ)) :
    permMean (fun σ => additiveDeficiency (fun i => (transformedWeight a u i : ℤ))
      (permPrefix (n / 2) σ)) ≤ (11175 / 1000000 : ℝ) * (n : ℝ) := by
  refine le_trans ?_ hlow
  rw [permMean_def, permMean_def]
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun σ _ =>
      additiveDeficiency_transformedWeight_le a u (permPrefix (n / 2) σ))
    (Nat.cast_nonneg _)

private lemma ss_prime_size_bounds {n Q₀ : ℕ} (hn40 : 40 ≤ n) (hQ₀ : 2 * Q₀ ≤ n)
    (P : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)}) :
    Q₀ ≤ P.1 ∧
    (2 : ℝ) ^ (certBEta * (n : ℝ)) ≤ (Fintype.card (ZMod P.1) : ℝ) ∧
    (Fintype.card (ZMod P.1) : ℝ) ≤
      4 * (12 * (n : ℝ) ^ 2 + 1) * (2 : ℝ) ^ (certBEta * (n : ℝ)) ∧
    (2 : ℝ) ^ (certBTau * (n : ℝ)) ≤ (P.1 : ℝ) := by
  have hPb := dyadicPrimePool_bounds (aliasLp_ge_14 n) P.2
  have hLp := aliasLp_bounds hn40
  have h2Lp_gt : (2 : ℝ) ^ (certBEta * (n : ℝ)) ≤ (2 : ℝ) ^ (aliasLp n) := by
    rw [← Real.rpow_natCast, certBEta_eq]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hLp.1.le
  have hP_gt : (2 : ℝ) ^ (aliasLp n) < (P.1 : ℝ) := by exact_mod_cast hPb.1
  have hP_lt : (P.1 : ℝ) < (2 : ℝ) ^ (aliasLp n + 1) := by exact_mod_cast hPb.2.1
  have hQ₀_le : Q₀ ≤ P.1 := by
    have hLp_ge : Q₀ ≤ aliasLp n := by
      have h1 : (Q₀ : ℝ) ≤ (51759 / 100000 : ℝ) * (n : ℝ) := by
        have : (2 : ℝ) * (Q₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hQ₀
        linarith
      have : (Q₀ : ℝ) < (aliasLp n : ℝ) := lt_of_le_of_lt h1 hLp.1
      exact_mod_cast this.le
    exact le_trans (le_trans hLp_ge (Nat.lt_two_pow_self (n := aliasLp n)).le) hPb.1.le
  have hcard : (Fintype.card (ZMod P.1) : ℝ) = (P.1 : ℝ) := by rw [ZMod.card]
  have hlb : (2 : ℝ) ^ (certBEta * (n : ℝ)) ≤ (P.1 : ℝ) := le_trans h2Lp_gt hP_gt.le
  have hub : (P.1 : ℝ) ≤ 4 * (12 * (n : ℝ) ^ 2 + 1) * (2 : ℝ) ^ (certBEta * (n : ℝ)) := by
    have h4 : (2 : ℝ) ^ (aliasLp n + 1) ≤ 4 * (2 : ℝ) ^ (certBEta * (n : ℝ)) := by
      rw [← Real.rpow_natCast, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), certBEta_eq]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      push_cast; linarith [hLp.2]
    have h12 : (1 : ℝ) ≤ 12 * (n : ℝ) ^ 2 + 1 := by nlinarith [sq_nonneg (n : ℝ)]
    have hpos : (0 : ℝ) ≤ 4 * (2 : ℝ) ^ (certBEta * (n : ℝ)) := by positivity
    nlinarith
  have htau : (2 : ℝ) ^ (certBTau * (n : ℝ)) ≤ (P.1 : ℝ) := by
    refine le_trans ?_ hlb
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    rw [certBTau_eq, certBEta_eq]
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  exact ⟨hQ₀_le, hcard ▸ hlb, hcard ▸ hub, htau⟩

private lemma ss_good_coin_correct (c : ℕ) {n b : ℕ} (inst : SubsetSumInstance n b)
    (ht : inst.t ≤ ∑ i : Fin n, inst.a i) (ω : SubsetSumCoins n)
    (hIso : ¬ (SubsetSumHasSolution inst = true ∧
      ¬ hasUniqueMin valPos
          (Finset.univ.filter fun x : Fin n → Bool =>
            ∑ i ∈ boolEquivFinset n x, inst.a i = inst.t) ω.1))
    (hAW : ¬ (ssAliasAlg c inst.a inst.t ω.1 ω.2.2.1 ω.2.2.2.1).1 = true)
    (hAM : ¬ (∃ s : Fin (12 * n ^ 2 + 1), ∃ I : Finset (Fin n),
      ∑ i ∈ I, (transformedWeight inst.a ω.1 i : ZMod ω.2.2.1.1) =
        (((1 + 12 * n ^ 2) * inst.t + s.val : ℕ) : ZMod ω.2.2.1.1) ∧
      ∑ i ∈ I, transformedWeight inst.a ω.1 i ≠ (1 + 12 * n ^ 2) * inst.t + s.val ∧
      I ∉ ssAliasRawOut inst.a inst.t ω.1 ω.2.2.1 ω.2.2.2.1 s))
    (hChk : ¬ ((checksumAlg (groupSplitZMod ω.2.2.1.1)
        (fun i => (transformedWeight inst.a ω.1 i : ZMod ω.2.2.1.1))
        (fun s : Fin (12 * n ^ 2 + 1) =>
          (((1 + 12 * n ^ 2) * inst.t + s.val : ℕ) : ZMod ω.2.2.1.1))
        (castChkCoins (dvd_dyadicPrimeProd ω.2.2.1.2) ω.2.2.2.2)).1 = true ∨
      ∃ s : Fin (12 * n ^ 2 + 1), (1 / 4 : ℝ) ≤
        ‖(checksumAlg (groupSplitZMod ω.2.2.1.1)
          (fun i => (transformedWeight inst.a ω.1 i : ZMod ω.2.2.1.1))
          (fun s : Fin (12 * n ^ 2 + 1) =>
            (((1 + 12 * n ^ 2) * inst.t + s.val : ℕ) : ZMod ω.2.2.1.1))
          (castChkCoins (dvd_dyadicPrimeProd ω.2.2.1.2) ω.2.2.2.2)).2 s -
          binChecksum (fun i => (transformedWeight inst.a ω.1 i : ZMod ω.2.2.1.1))
            (castChkCoins (dvd_dyadicPrimeProd ω.2.2.1.2) ω.2.2.2.2).1
            ((((1 + 12 * n ^ 2) * inst.t + s.val : ℕ) : ZMod ω.2.2.1.1))‖)) :
    subsetSumDecider c inst ω = SubsetSumHasSolution inst := by
  classical
  rcases ω with ⟨u, σ_pre, P, ω_alias, ω_chk⟩
  dsimp only at hIso hAW hAM hChk
  unfold subsetSumDecider
  dsimp only
  have hnotlt : ¬ ∑ i : Fin n, inst.a i < inst.t := not_lt.mpr ht
  simp only [hnotlt, ↓reduceIte]
  cases hpre : prelimSubsetSumDP inst.a inst.t σ_pre with
  | some ans =>
    rw [SubsetSumHasSolution_def]
    exact prelimSubsetSumDP_sound inst.a inst.t σ_pre hpre
  | none =>
    have hAW_f : (ssAliasAlg c inst.a inst.t u P ω_alias).1 = false := by
      cases hb : (ssAliasAlg c inst.a inst.t u P ω_alias).1
      · rfl
      · exact absurd hb hAW
    push Not at hChk
    have hChk_f : (checksumAlg (groupSplitZMod P.1)
        (fun i => (transformedWeight inst.a u i : ZMod P.1))
        (fun s : Fin (12 * n ^ 2 + 1) =>
          (((1 + 12 * n ^ 2) * inst.t + s.val : ℕ) : ZMod P.1))
        (castChkCoins (dvd_dyadicPrimeProd P.2) ω_chk)).1 = false := by
      cases hb : (checksumAlg (groupSplitZMod P.1)
          (fun i => (transformedWeight inst.a u i : ZMod P.1))
          (fun s : Fin (12 * n ^ 2 + 1) =>
            (((1 + 12 * n ^ 2) * inst.t + s.val : ℕ) : ZMod P.1))
          (castChkCoins (dvd_dyadicPrimeProd P.2) ω_chk)).1
      · rfl
      · exact absurd hb hChk.1
    simp only [hAW_f, hChk_f, Bool.false_eq_true, ↓reduceIte]
    let bMod : Fin n → ZMod P.1 := fun i => (transformedWeight inst.a u i : ZMod P.1)
    let ρMod : Fin (12 * n ^ 2 + 1) → ZMod P.1 :=
      fun s => (((1 + 12 * n ^ 2) * inst.t + s.val : ℕ) : ZMod P.1)
    let ExactSol : Fin (12 * n ^ 2 + 1) → Finset (Finset (Fin n)) := fun s =>
      Finset.univ.filter fun I : Finset (Fin n) =>
        ∑ i ∈ I, transformedWeight inst.a u i = (1 + 12 * n ^ 2) * inst.t + s.val
    have hSub : ∀ s, ExactSol s ⊆ Finset.univ.filter fun I : Finset (Fin n) =>
        ∑ i ∈ I, bMod i = ρMod s := fun s I hI => by
      have heq := (Finset.mem_filter.mp hI).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ I, ?_⟩
      dsimp only [bMod, ρMod]
      rw [← Nat.cast_sum, heq]
    have hAlias : ∀ s, (ssAliasAlg c inst.a inst.t u P ω_alias).2 s =
        (Finset.univ.filter fun I : Finset (Fin n) => ∑ i ∈ I, bMod i = ρMod s) \ ExactSol s := by
      intro s
      ext I
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, ExactSol]
      constructor
      · intro hmem
        exact ssAliasAlg_sound c inst.a inst.t u P ω_alias hAW_f s hmem
      · rintro ⟨hmod, hne⟩
        rw [ssAliasAlg_out_of_not_aborted c inst.a inst.t u P ω_alias hAW_f]
        by_contra hnot
        exact hAM ⟨s, I, hmod, hne, hnot⟩
    have hdec := decisionFromEst_correct bMod ρMod
      (castChkCoins (dvd_dyadicPrimeProd P.2) ω_chk).1 ExactSol
      (ssAliasAlg c inst.a inst.t u P ω_alias).2
      (checksumAlg (groupSplitZMod P.1) bMod ρMod
        (castChkCoins (dvd_dyadicPrimeProd P.2) ω_chk)).2
      hSub hAlias hChk.2
    have h12 : 1 + n * (12 * n) = 1 + 12 * n ^ 2 := by ring
    cases hsol : SubsetSumHasSolution inst with
    | false =>
      refine hdec.1 fun s => ?_
      ext I
      simp only [ExactSol, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      intro hI
      have hhas : ∃ J : Finset (Fin n), ∑ i ∈ J, inst.a i = inst.t :=
        (subsetSum_iff_transformed inst.a u inst.t).mpr
          ⟨s.val, by have := s.isLt; nlinarith, I, by rw [h12]; exact hI⟩
      rw [SubsetSumHasSolution_def, decide_eq_false_iff_not] at hsol
      exact hsol hhas
    | true =>
      have huniq : hasUniqueMin valPos
          (Finset.univ.filter fun x : Fin n → Bool =>
            ∑ i ∈ boolEquivFinset n x, inst.a i = inst.t) u := by
        by_contra hnot; exact hIso ⟨hsol, hnot⟩
      obtain ⟨sNat, hsLe, I₀, hI₀_ex, hI₀_u⟩ := subsetSum_isolated_target inst.a u inst.t huniq
      let s₀ : Fin (12 * n ^ 2 + 1) := ⟨sNat, by nlinarith⟩
      refine hdec.2 ⟨s₀, ?_⟩
      have heq_sing : ExactSol s₀ = {I₀} := by
        ext J
        simp only [ExactSol, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, s₀]
        constructor
        · intro hJ; exact hI₀_u J (by rw [h12]; exact hJ)
        · rintro rfl; rw [← h12]; exact hI₀_ex
      rw [heq_sing, Finset.card_singleton]

/-! ### Part 4: Flagship Worst-Case Subset Sum Correctness (`>= 5 / 6`) & Combined Theorem -/

/-- **Every-Input Worst-Case Correctness Probability for Subset Sum (`>= 5 / 6`):**
For every `c : ℕ`, there exists `n₀` such that for all `n >= n₀`, `b <= n^c`, and EVERY worst-case
instance `inst : SubsetSumInstance n b` (BOTH YES-instances and NO-instances, arbitrary `t : ℕ`),
the exact fraction of coins `ω ∈ SubsetSumCoins n` on which
`subsetSumDecider c inst ω = SubsetSumHasSolution inst` is at least `5 / 6`. -/
theorem subsetSumDecider_correct_prob_ge (c : ℕ) :
    ∃ n₀ : ℕ, 500 ≤ n₀ ∧ ∀ {n b : ℕ}, n₀ ≤ n → b ≤ n ^ c →
      ∀ (inst : SubsetSumInstance n b),
        (5 : ℝ) / 6 ≤
          unifProb (fun ω : SubsetSumCoins n =>
            subsetSumDecider c inst ω = SubsetSumHasSolution inst) := by
  obtain ⟨n_gp, hn_gp40, hgp⟩ := ssAlias_goodPrime_fail_prob_le c
  obtain ⟨n_comp, hn_comp20k, hcomp⟩ := ssAlias_complete_fail_prob_le
  obtain ⟨n_chk, Q₀, _, hchk⟩ := checksumAlg_spec
  let n₀ := max (max 1000000000000 (max n_gp n_comp)) (max n_chk (2 * Q₀))
  refine ⟨n₀, by omega, fun {n b} hn hb inst => ?_⟩
  classical
  have hn_big : 1000000000000 ≤ n :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn_gp : n_gp ≤ n :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hn
  have hn_comp : n_comp ≤ n :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hn
  have hn_chk : n_chk ≤ n :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn_Q₀ : 2 * Q₀ ≤ n :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hcompl := unifProb_compl (fun ω : SubsetSumCoins n =>
    subsetSumDecider c inst ω = SubsetSumHasSolution inst)
  suffices hfail : unifProb (fun ω : SubsetSumCoins n =>
      subsetSumDecider c inst ω ≠ SubsetSumHasSolution inst) ≤ 1 / 6 by linarith
  -- Case 0: Trivial NO-instance (`sum_i a_i < t`) -> error probability = 0.
  by_cases htriv : ∑ i : Fin n, inst.a i < inst.t
  · have hno : SubsetSumHasSolution inst = false := by
      rw [SubsetSumHasSolution_def, decide_eq_false_iff_not]
      rintro ⟨I, hI⟩
      have hle : ∑ i ∈ I, inst.a i ≤ ∑ i : Fin n, inst.a i :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      omega
    have hzero : unifProb (fun ω : SubsetSumCoins n =>
        subsetSumDecider c inst ω ≠ SubsetSumHasSolution inst) = 0 := by
      refine (unifProb_congr fun ω => ?_).trans unifProb_false
      unfold subsetSumDecider
      simp [htriv, hno]
    rw [hzero]; norm_num
  -- Now `inst.t ≤ ∑ i, inst.a i`: split on Phase 2 half-deficiency dichotomy.
  have ht : inst.t ≤ ∑ i : Fin n, inst.a i := not_lt.mp htriv
  by_cases hlow : permMean (fun σ => additiveDeficiency (fun i => (inst.a i : ℤ))
      (permPrefix (n / 2) σ)) ≤ (11175 / 1000000 : ℝ) * (n : ℝ)
  · -- Case 2 (Low Deficiency): compose all 5 bad events on `SubsetSumCoins n`.
    let BadIso (ω : SubsetSumCoins n) : Prop :=
      SubsetSumHasSolution inst = true ∧
      ¬ hasUniqueMin valPos
          (Finset.univ.filter fun x : Fin n → Bool =>
            ∑ i ∈ boolEquivFinset n x, inst.a i = inst.t) ω.1
    let BadGP (ω : SubsetSumCoins n) : Prop := ¬ ssGoodPrime inst.a ω.1 ω.2.2.1
    let BadAW (ω : SubsetSumCoins n) : Prop :=
      (ssAliasAlg c inst.a inst.t ω.1 ω.2.2.1 ω.2.2.2.1).1 = true
    let BadAM (ω : SubsetSumCoins n) : Prop :=
      ssGoodPrime inst.a ω.1 ω.2.2.1 ∧
      ∃ s : Fin (12 * n ^ 2 + 1), ∃ I : Finset (Fin n),
        ∑ i ∈ I, (transformedWeight inst.a ω.1 i : ZMod ω.2.2.1.1) =
          (((1 + 12 * n ^ 2) * inst.t + s.val : ℕ) : ZMod ω.2.2.1.1) ∧
        ∑ i ∈ I, transformedWeight inst.a ω.1 i ≠ (1 + 12 * n ^ 2) * inst.t + s.val ∧
        I ∉ ssAliasRawOut inst.a inst.t ω.1 ω.2.2.1 ω.2.2.2.1 s
    let BadChk (ω : SubsetSumCoins n) : Prop :=
      let P := ω.2.2.1
      let ω_P := castChkCoins (dvd_dyadicPrimeProd P.2) ω.2.2.2.2
      let bMod : Fin n → ZMod P.1 := fun i => (transformedWeight inst.a ω.1 i : ZMod P.1)
      let ρMod : Fin (12 * n ^ 2 + 1) → ZMod P.1 :=
        fun s => (((1 + 12 * n ^ 2) * inst.t + s.val : ℕ) : ZMod P.1)
      (checksumAlg (groupSplitZMod P.1) bMod ρMod ω_P).1 = true ∨
      ∃ s : Fin (12 * n ^ 2 + 1),
        (1 / 4 : ℝ) ≤ ‖(checksumAlg (groupSplitZMod P.1) bMod ρMod ω_P).2 s -
          binChecksum bMod ω_P.1 (ρMod s)‖
    have hcover : ∀ ω : SubsetSumCoins n,
        subsetSumDecider c inst ω ≠ SubsetSumHasSolution inst →
        BadIso ω ∨ BadGP ω ∨ BadAW ω ∨ BadAM ω ∨ BadChk ω := fun ω hne => by
      by_contra hgood
      push Not at hgood
      rcases hgood with ⟨h1, h2, h3, h4, h5⟩
      have hgp_true : ssGoodPrime inst.a ω.1 ω.2.2.1 := not_not.mp h2
      have hAM_no : ¬ (∃ s : Fin (12 * n ^ 2 + 1), ∃ I : Finset (Fin n),
          ∑ i ∈ I, (transformedWeight inst.a ω.1 i : ZMod ω.2.2.1.1) =
            (((1 + 12 * n ^ 2) * inst.t + s.val : ℕ) : ZMod ω.2.2.1.1) ∧
          ∑ i ∈ I, transformedWeight inst.a ω.1 i ≠ (1 + 12 * n ^ 2) * inst.t + s.val ∧
          I ∉ ssAliasRawOut inst.a inst.t ω.1 ω.2.2.1 ω.2.2.2.1 s) := fun h => h4 ⟨hgp_true, h⟩
      exact hne (ss_good_coin_correct c inst ht ω h1 h3 hAM_no h5)
    have hP_iso : unifProb BadIso ≤ 1 / 12 := ss_badIso_prob_le (by omega) inst
    have hP_gp : unifProb BadGP ≤ 1 / 192 := by
      rw [unifProb_prod (fun u (r : Equiv.Perm (Fin n) ×
          {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)} × AliasCoins n ×
          ChkCoins (dyadicPrimeProd (aliasLp n)) n) => ¬ ssGoodPrime inst.a u r.2.1)]
      refine (unifAvg_le_of_pointwise fun u => ?_).trans (unifAvg_const _).le
      rw [unifProb_prod_snd (Ω₁ := Equiv.Perm (Fin n)) (fun (r :
          {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)} × AliasCoins n ×
          ChkCoins (dyadicPrimeProd (aliasLp n)) n) => ¬ ssGoodPrime inst.a u r.1)]
      rw [unifProb_prod_fst (Ω₁ := {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)})
        (fun P => ¬ ssGoodPrime inst.a u P)]
      exact hgp hn_gp hb inst.a u inst.ha
    have hP_aw : unifProb BadAW ≤ 1 / 48 := by
      rw [unifProb_prod (fun u (r : Equiv.Perm (Fin n) ×
          {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)} × AliasCoins n ×
          ChkCoins (dyadicPrimeProd (aliasLp n)) n) =>
        (ssAliasAlg c inst.a inst.t u r.2.1 r.2.2.1).1 = true)]
      refine (unifAvg_le_of_pointwise fun u => ?_).trans (unifAvg_const _).le
      rw [unifProb_prod_snd (Ω₁ := Equiv.Perm (Fin n)) (fun (r :
          {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)} × AliasCoins n ×
          ChkCoins (dyadicPrimeProd (aliasLp n)) n) =>
        (ssAliasAlg c inst.a inst.t u r.1 r.2.1).1 = true)]
      let eAssoc : ({p : ℕ // p ∈ dyadicPrimePool (aliasLp n)} × AliasCoins n ×
          ChkCoins (dyadicPrimeProd (aliasLp n)) n) ≃
          ({p : ℕ // p ∈ dyadicPrimePool (aliasLp n)} × AliasCoins n) ×
          ChkCoins (dyadicPrimeProd (aliasLp n)) n :=
        (Equiv.prodAssoc _ _ _).symm
      rw [← unifProb_equiv eAssoc.symm]
      change unifProb (fun y : ({p : ℕ // p ∈ dyadicPrimePool (aliasLp n)} × AliasCoins n) ×
          ChkCoins (dyadicPrimeProd (aliasLp n)) n =>
        (ssAliasAlg c inst.a inst.t u y.1.1 y.1.2).1 = true) ≤ 1 / 48
      rw [unifProb_prod_fst (Ω₁ := {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)} × AliasCoins n)
        (fun p => (ssAliasAlg c inst.a inst.t u p.1 p.2).1 = true)]
      rw [unifProb_congr (fun p : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)} × AliasCoins n =>
        ssAliasAlg_aborted_iff c inst.a inst.t u p.1 p.2)]
      exact ssAlias_workCap_fail_prob_le c (by omega) hb inst.a inst.ha inst.t ht u
    have hP_am : unifProb BadAM ≤ 1 / 96 := by
      rw [unifProb_prod (fun u (r : Equiv.Perm (Fin n) ×
          {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)} × AliasCoins n ×
          ChkCoins (dyadicPrimeProd (aliasLp n)) n) =>
        ssGoodPrime inst.a u r.2.1 ∧
        ∃ s : Fin (12 * n ^ 2 + 1), ∃ I : Finset (Fin n),
          ∑ i ∈ I, (transformedWeight inst.a u i : ZMod r.2.1.1) =
            (((1 + 12 * n ^ 2) * inst.t + s.val : ℕ) : ZMod r.2.1.1) ∧
          ∑ i ∈ I, transformedWeight inst.a u i ≠ (1 + 12 * n ^ 2) * inst.t + s.val ∧
          I ∉ ssAliasRawOut inst.a inst.t u r.2.1 r.2.2.1 s)]
      refine (unifAvg_le_of_pointwise fun u => ?_).trans (unifAvg_const _).le
      rw [unifProb_prod_snd (Ω₁ := Equiv.Perm (Fin n)) (fun (r :
          {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)} × AliasCoins n ×
          ChkCoins (dyadicPrimeProd (aliasLp n)) n) =>
        ssGoodPrime inst.a u r.1 ∧
        ∃ s : Fin (12 * n ^ 2 + 1), ∃ I : Finset (Fin n),
          ∑ i ∈ I, (transformedWeight inst.a u i : ZMod r.1.1) =
            (((1 + 12 * n ^ 2) * inst.t + s.val : ℕ) : ZMod r.1.1) ∧
          ∑ i ∈ I, transformedWeight inst.a u i ≠ (1 + 12 * n ^ 2) * inst.t + s.val ∧
          I ∉ ssAliasRawOut inst.a inst.t u r.1 r.2.1 s)]
      rw [unifProb_prod (fun P (r : AliasCoins n × ChkCoins (dyadicPrimeProd (aliasLp n)) n) =>
        ssGoodPrime inst.a u P ∧
        ∃ s : Fin (12 * n ^ 2 + 1), ∃ I : Finset (Fin n),
          ∑ i ∈ I, (transformedWeight inst.a u i : ZMod P.1) =
            (((1 + 12 * n ^ 2) * inst.t + s.val : ℕ) : ZMod P.1) ∧
          ∑ i ∈ I, transformedWeight inst.a u i ≠ (1 + 12 * n ^ 2) * inst.t + s.val ∧
          I ∉ ssAliasRawOut inst.a inst.t u P r.1 s)]
      refine (unifAvg_le_of_pointwise fun P => ?_).trans (unifAvg_const _).le
      rw [unifProb_prod_fst (Ω₁ := AliasCoins n) (fun ω_al =>
        ssGoodPrime inst.a u P ∧
        ∃ s : Fin (12 * n ^ 2 + 1), ∃ I : Finset (Fin n),
          ∑ i ∈ I, (transformedWeight inst.a u i : ZMod P.1) =
            (((1 + 12 * n ^ 2) * inst.t + s.val : ℕ) : ZMod P.1) ∧
          ∑ i ∈ I, transformedWeight inst.a u i ≠ (1 + 12 * n ^ 2) * inst.t + s.val ∧
          I ∉ ssAliasRawOut inst.a inst.t u P ω_al s)]
      by_cases hgpP : ssGoodPrime inst.a u P
      · refine (unifProb_mono fun _ h => h.2).trans ?_
        exact hcomp hn_comp inst.a inst.t u P hgpP (ss_lowDef_transformed inst.a u hlow)
      · have hz : unifProb (fun ω_al : AliasCoins n =>
            ssGoodPrime inst.a u P ∧
            ∃ s : Fin (12 * n ^ 2 + 1), ∃ I : Finset (Fin n),
              ∑ i ∈ I, (transformedWeight inst.a u i : ZMod P.1) =
                (((1 + 12 * n ^ 2) * inst.t + s.val : ℕ) : ZMod P.1) ∧
              ∑ i ∈ I, transformedWeight inst.a u i ≠ (1 + 12 * n ^ 2) * inst.t + s.val ∧
              I ∉ ssAliasRawOut inst.a inst.t u P ω_al s) = 0 :=
          (unifProb_congr fun _ => ⟨fun h => absurd h.1 hgpP, False.elim⟩).trans unifProb_false
        rw [hz]; norm_num
    have hP_chk : unifProb BadChk ≤ 1 / 32 := by
      let eChk : SubsetSumCoins n ≃
          ((Fin n → Fin (12 * n)) × Equiv.Perm (Fin n) ×
            {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)} × AliasCoins n) ×
          ChkCoins (dyadicPrimeProd (aliasLp n)) n :=
        { toFun := fun ω => ((ω.1, ω.2.1, ω.2.2.1, ω.2.2.2.1), ω.2.2.2.2)
          invFun := fun y => (y.1.1, y.1.2.1, y.1.2.2.1, y.1.2.2.2, y.2)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← unifProb_equiv eChk.symm]
      change unifProb (fun y : ((Fin n → Fin (12 * n)) × Equiv.Perm (Fin n) ×
            {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)} × AliasCoins n) ×
          ChkCoins (dyadicPrimeProd (aliasLp n)) n =>
        BadChk (y.1.1, y.1.2.1, y.1.2.2.1, y.1.2.2.2, y.2)) ≤ 1 / 32
      rw [unifProb_prod (fun (pre : (Fin n → Fin (12 * n)) × Equiv.Perm (Fin n) ×
            {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)} × AliasCoins n)
          (ω_chk : ChkCoins (dyadicPrimeProd (aliasLp n)) n) =>
        BadChk (pre.1, pre.2.1, pre.2.2.1, pre.2.2.2, ω_chk))]
      refine (unifAvg_le_of_pointwise fun ⟨u, σ_pre, P, ω_al⟩ => ?_).trans (unifAvg_const _).le
      dsimp only [BadChk]
      rw [unifProb_castChkCoins (dvd_dyadicPrimeProd P.2) (fun ω_P : ChkCoins P.1 n =>
        let bMod : Fin n → ZMod P.1 := fun i => (transformedWeight inst.a u i : ZMod P.1)
        let ρMod : Fin (12 * n ^ 2 + 1) → ZMod P.1 :=
          fun s => (((1 + 12 * n ^ 2) * inst.t + s.val : ℕ) : ZMod P.1)
        (checksumAlg (groupSplitZMod P.1) bMod ρMod ω_P).1 = true ∨
        ∃ s : Fin (12 * n ^ 2 + 1),
          (1 / 4 : ℝ) ≤ ‖(checksumAlg (groupSplitZMod P.1) bMod ρMod ω_P).2 s -
            binChecksum bMod ω_P.1 (ρMod s)‖)]
      obtain ⟨hQ₀_le, hG_lb, hG_ub, hmaxS⟩ := ss_prime_size_bounds (by omega) hn_Q₀ P
      exact hchk (groupSplitZMod P.1) (fun i => (transformedWeight inst.a u i : ZMod P.1))
        (fun s : Fin (12 * n ^ 2 + 1) =>
          (((1 + 12 * n ^ 2) * inst.t + s.val : ℕ) : ZMod P.1))
        hn_chk hQ₀_le le_rfl (by rw [groupSplitZMod_splitPoly]; omega) hG_lb hG_ub
        (by rw [groupSplitZMod_maxS]; exact hmaxS)
    have hunion : unifProb (fun ω : SubsetSumCoins n =>
        BadIso ω ∨ BadGP ω ∨ BadAW ω ∨ BadAM ω ∨ BadChk ω) ≤
        unifProb BadIso + unifProb BadGP + unifProb BadAW + unifProb BadAM + unifProb BadChk := by
      have h1 := unifProb_or_le BadIso (fun ω => BadGP ω ∨ BadAW ω ∨ BadAM ω ∨ BadChk ω)
      have h2 := unifProb_or_le BadGP (fun ω => BadAW ω ∨ BadAM ω ∨ BadChk ω)
      have h3 := unifProb_or_le BadAW (fun ω => BadAM ω ∨ BadChk ω)
      have h4 := unifProb_or_le BadAM BadChk
      linarith
    exact (unifProb_mono hcover).trans (hunion.trans (by linarith))
  · -- Case 1 (High Deficiency): Phase 2 `prelimSubsetSumDP` succeeds with prob >= 47/48 >= 5/6!
    have himp : ∀ ω : SubsetSumCoins n,
        subsetSumDecider c inst ω ≠ SubsetSumHasSolution inst →
        prelimSubsetSumDP inst.a inst.t ω.2.1 = none := fun ω hne => by
      cases hpre : prelimSubsetSumDP inst.a inst.t ω.2.1 with
      | none => rfl
      | some ans =>
        exfalso
        have hdec : subsetSumDecider c inst ω = ans := by
          unfold subsetSumDecider
          have hnotlt : ¬ ∑ i : Fin n, inst.a i < inst.t := not_lt.mpr ht
          simp [hnotlt, hpre]
        rw [SubsetSumHasSolution_def] at hne
        exact hne (hdec.trans (prelimSubsetSumDP_sound inst.a inst.t ω.2.1 hpre))
    refine (unifProb_mono himp).trans ?_
    rw [unifProb_prod_snd (Ω₁ := Fin n → Fin (12 * n)) (fun (r : Equiv.Perm (Fin n) ×
        {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)} × AliasCoins n ×
        ChkCoins (dyadicPrimeProd (aliasLp n)) n) => prelimSubsetSumDP inst.a inst.t r.1 = none)]
    rw [unifProb_prod_fst (Ω₁ := Equiv.Perm (Fin n))
      (fun σ => prelimSubsetSumDP inst.a inst.t σ = none)]
    exact (prelimSubsetSumDP_highDef_fail_le hn_big inst.a inst.t hlow).trans (by norm_num)

/-- **Combined End-to-End Worst-Case Subset Sum Theorem (`O*(2^{0.48885 n})`, prob `>= 5 / 6`):**
Packages the deterministic every-execution work bound and every-input correctness probability
on the single finite joint product probability space `SubsetSumCoins n`. -/
theorem endToEnd_worstCase_subsetSum_048885 (c : ℕ) :
    ∃ (n₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ {n b : ℕ}, n₀ ≤ n → b ≤ n ^ c →
      ∀ (inst : SubsetSumInstance n b),
        (∀ ω : SubsetSumCoins n,
          0 ≤ subsetSumWork c inst ω ∧
          subsetSumWork c inst ω ≤ C * (2 : ℝ) ^ ((48885 / 100000 : ℝ) * (n : ℝ))) ∧
        (5 : ℝ) / 6 ≤
          unifProb (fun ω : SubsetSumCoins n =>
            subsetSumDecider c inst ω = SubsetSumHasSolution inst) := by
  obtain ⟨C, hC, hwork⟩ := subsetSumDecider_worstCase_work c
  obtain ⟨n₀, hn₀, hcorr⟩ := subsetSumDecider_correct_prob_ge c
  exact ⟨n₀, C, hC, fun {n b} hn hb inst =>
    ⟨fun ω => ⟨subsetSumWork_nonneg c inst ω, hwork (le_trans hn₀ hn) inst ω⟩,
     hcorr hn hb inst⟩⟩

end Papers.subset_sum_product_0488
