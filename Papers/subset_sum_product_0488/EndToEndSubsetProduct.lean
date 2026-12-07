module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.ZMod.Basic
public import Papers.subset_sum_product_0488.AliasCore
public import Papers.subset_sum_product_0488.AliasEngine
public import Papers.subset_sum_product_0488.AliasSubsetProduct
public import Papers.subset_sum_product_0488.AliasSubsetSum
public import Papers.subset_sum_product_0488.BoxcarBlocks
public import Papers.subset_sum_product_0488.ChecksumAlgorithm
public import Papers.subset_sum_product_0488.ChecksumEstimator
public import Papers.subset_sum_product_0488.ChecksumWork
public import Papers.subset_sum_product_0488.Deficiency
public import Papers.subset_sum_product_0488.EndToEndSubsetSum
public import Papers.subset_sum_product_0488.FiniteProbSpace
public import Papers.subset_sum_product_0488.Isolation
public import Papers.subset_sum_product_0488.PrelimSearch

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# End-to-End Randomized `O*(2^{0.48885 n})` Worst-Case Exact Subset Product Decider

Constructs the literal end-to-end randomized Exact Subset Product decision procedure
`subsetProductDecider` and honest every-execution operation counter `subsetProductWork` on ONE
single non-dependent finite product probability space `SubsetProductCoins n`, with ZERO integer
factoring of the inputs `a_i` or target `t`, composing all five phases:
1. Phase 1: MVV random tie-breaking weights `u : Fin n → Fin (12 * n)`.
2. Phase 2: Early-abort multiplicative deficiency DP (`prelimSubsetProductDP`).
3. Phase 3: Uniform dyadic prime `P ∈ dyadicPrimePool (aliasLp n)`, Las Vegas primitive-root
   search `findPrimRoot`, and BSGS discrete logs `bsgsDlog` in `(ZMod P)ˣ` (ZERO factoring of
   `a_i` or `t`).
4. Phase 4: Hard-capped `T`-trial biased `beta = 14/37` alias extraction (`spAliasAlg`) using
   rational-cleared `ratVal` / `multDiscrepancy` exactness filtering.
5. Phase 5: Hard-capped Boxcar-10 Fourier checksum estimation (`checksumAlg`) over
   `ZMod (P - 1) × ZMod (12 * n^2 + 1)` and exact alias-cancellation `1 / 2`-threshold decision
   (`decisionFromEst`).

`subsetProductDecider` NEVER inspects `SubsetProductHasSolution`. Main theorems:
- `subsetProductDecider_worstCase_work`: deterministic every-execution bound `<= C * 2^{0.48885 n}`.
- `subsetProductDecider_correct_prob_ge`: every-input (both YES and NO) success probability
  `>= 5 / 6`.
- `endToEnd_worstCase_subsetProduct_048885_noFactoring`: combined flagship theorem.
-/

public section

namespace Papers.subset_sum_product_0488

open scoped BigOperators

/-! ### Part 1: Single Non-Dependent Joint Product Coin Space & Decider Definition -/

instance instNeZeroDyadicPrimeSubOneProd (L : ℕ) : NeZero (dyadicPrimeSubOneProd L) :=
  ⟨(dyadicPrimeSubOneProd_pos L).ne'⟩

/-- Number of independent primitive-root trials (`64 * (n + 1)`), ensuring failure probability
`<= exp(-64) <= 1 / 192`. -/
def primRootTrials (n : ℕ) : ℕ := 64 * (n + 1)

/-- Single non-dependent finite joint product probability space for Worst-Case Exact Subset
Product: `(u, σ_pre, P, gCoins, ω_alias, ω_chk)`. -/
abbrev SubsetProductCoins (n : ℕ) :=
  (Fin n → Fin (12 * n)) ×
  Equiv.Perm (Fin n) ×
  {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)} ×
  (Fin (primRootTrials n) → Fin (dyadicPrimeSubOneProd (aliasLp n))) ×
  AliasCoins n ×
  ChkCoins (dyadicPrimeSubOneProd (aliasLp n) * (12 * n ^ 2 + 1)) n

instance instNonemptyPrimRootCoins (n : ℕ) :
    Nonempty (Fin (primRootTrials n) → Fin (dyadicPrimeSubOneProd (aliasLp n))) :=
  ⟨fun _ => ⟨0, dyadicPrimeSubOneProd_pos (aliasLp n)⟩⟩

instance instNonemptySubsetProductCoins (n : ℕ) : Nonempty (SubsetProductCoins n) :=
  ⟨(Classical.arbitrary _, 1, Classical.arbitrary _, Classical.arbitrary _, Classical.arbitrary _,
    Classical.arbitrary _)⟩

/-- Selected primitive-root candidate in `ZMod P.1` extracted from `gCoins`. -/
def spSelectedPrimRoot {n : ℕ} (P : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)})
    (gCoins : Fin (primRootTrials n) → Fin (dyadicPrimeSubOneProd (aliasLp n))) : ZMod P.1 :=
  findPrimRoot P.1 (fun j =>
    (finToZModUnit (P := P.1) ⟨(gCoins j).val % (P.1 - 1),
      Nat.mod_lt _ (Nat.sub_pos_of_lt (dyadicPrimePool_prime P.2).one_lt)⟩ : ZMod P.1))

/-- Phase 3 validation gate: returns `some g` iff `P` divides no `a_i` or `t` and
`spSelectedPrimRoot P gCoins` is a verified primitive root modulo `P`. -/
def spPrimRootOpt {n : ℕ} (a : Fin n → ℕ) (t : ℕ)
    (gCoins : Fin (primRootTrials n) → Fin (dyadicPrimeSubOneProd (aliasLp n)))
    (P : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)}) : Option (ZMod P.1) :=
  let g := spSelectedPrimRoot P gCoins
  if (∀ i : Fin n, ¬ P.1 ∣ a i) ∧ ¬ P.1 ∣ t ∧ isPrimRoot P.1 g = true then some g else none

private lemma spPrimRootOpt_spec {n : ℕ} (a : Fin n → ℕ) (t : ℕ)
    (gCoins : Fin (primRootTrials n) → Fin (dyadicPrimeSubOneProd (aliasLp n)))
    (P : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)}) (g : ZMod P.1)
    (h : spPrimRootOpt a t gCoins P = some g) :
    isPrimRoot P.1 g = true ∧ (∀ i, ¬ P.1 ∣ a i) ∧ ¬ P.1 ∣ t := by
  unfold spPrimRootOpt at h
  dsimp only at h
  split_ifs at h with hc
  injection h with hg
  rw [← hg]
  exact ⟨hc.2.2, hc.1, hc.2.1⟩

/-- Concrete randomized Exact Subset Product decision procedure on `SubsetProductCoins n`.
Never inspects `SubsetProductHasSolution` and performs ZERO integer factoring of `a_i` or `t`. -/
noncomputable def subsetProductDecider (c : ℕ) {n b : ℕ} (inst : SubsetProductInstance n b)
    (ω : SubsetProductCoins n) : Bool :=
  let u := ω.1
  let σ_pre := ω.2.1
  let P := ω.2.2.1
  let gCoins := ω.2.2.2.1
  let ω_alias := ω.2.2.2.2.1
  let ω_chk := ω.2.2.2.2.2
  if inst.t = 0 ∨ ∏ i : Fin n, inst.a i < inst.t then false
  else
    match prelimSubsetProductDP inst.a inst.t σ_pre with
    | some ans => ans
    | none =>
      match spPrimRootOpt inst.a inst.t gCoins P with
      | none => false
      | some g =>
        let aliasRes := spAliasAlg c inst.a inst.t u P g ω_alias
        if aliasRes.1 then false
        else
          let hdvd : (P.1 - 1) * (12 * n ^ 2 + 1) ∣
              dyadicPrimeSubOneProd (aliasLp n) * (12 * n ^ 2 + 1) :=
            mul_dvd_mul_right (sub_one_dvd_dyadicPrimeSubOneProd P.2) (12 * n ^ 2 + 1)
          let ω_Q : ChkCoins ((P.1 - 1) * (12 * n ^ 2 + 1)) n := castChkCoins hdvd ω_chk
          let bMod : Fin n → ZMod (P.1 - 1) × ZMod (12 * n ^ 2 + 1) :=
            fun i => ((bsgsDlog P.1 g (inst.a i : ZMod P.1) : ZMod (P.1 - 1)),
              (valPos (u i) : ZMod (12 * n ^ 2 + 1)))
          let ρMod : Fin (12 * n ^ 2 + 1) → ZMod (P.1 - 1) × ZMod (12 * n ^ 2 + 1) :=
            fun s => ((bsgsDlog P.1 g (inst.t : ZMod P.1) : ZMod (P.1 - 1)),
              (s.val : ZMod (12 * n ^ 2 + 1)))
          let chkRes := checksumAlg (groupSplitZModProd (P.1 - 1) (12 * n ^ 2 + 1))
            bMod ρMod ω_Q
          if chkRes.1 then false
          else decisionFromEst ω_Q.1 chkRes.2 aliasRes.2

/-- Phase 3 preprocessing work counter: charges product/divisibility checks, `O(sqrt P)` factoring
of `P - 1`, `primRootTrials n` primitive-root tests, and `n + 1` BSGS discrete logarithms in
`(ZMod P)ˣ` (ZERO factoring of `a_i` or `t`). -/
noncomputable def spPreprocWork (n : ℕ) (P : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)}) : ℝ :=
  ((n : ℝ) + 1) +
  2 * ((Nat.sqrt P.1 : ℝ) + 1) +
  (primRootTrials n : ℝ) * ((aliasLp n : ℝ) + 1) ^ 2 +
  ((n : ℝ) + 1) * ((aliasLp n : ℝ) + 1) * (2 * ((Nat.sqrt P.1 : ℝ) + 1))

lemma spPreprocWork_nonneg (n : ℕ) (P : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)}) :
    0 ≤ spPreprocWork n P := by
  unfold spPreprocWork; positivity

/-- Honest non-negative every-execution work counter for `subsetProductDecider`:
charges Phase 2 preliminary DP, Phase 3 primitive-root & BSGS discrete-log preprocessing,
Phase 4 hard-capped alias extraction, Phase 5 hard-capped Boxcar-10 Fourier checksum estimation,
and final exact alias-cancellation + `1 / 2`-threshold decision. -/
noncomputable def subsetProductWork (c : ℕ) {n b : ℕ} (inst : SubsetProductInstance n b)
    (ω : SubsetProductCoins n) : ℝ :=
  let u := ω.1
  let P := ω.2.2.1
  let gCoins := ω.2.2.2.1
  let ω_alias := ω.2.2.2.2.1
  let ω_chk := ω.2.2.2.2.2
  let phase45 : ℝ :=
    match spPrimRootOpt inst.a inst.t gCoins P with
    | none => 0
    | some g =>
      let hdvd : (P.1 - 1) * (12 * n ^ 2 + 1) ∣
          dyadicPrimeSubOneProd (aliasLp n) * (12 * n ^ 2 + 1) :=
        mul_dvd_mul_right (sub_one_dvd_dyadicPrimeSubOneProd P.2) (12 * n ^ 2 + 1)
      let ω_Q : ChkCoins ((P.1 - 1) * (12 * n ^ 2 + 1)) n := castChkCoins hdvd ω_chk
      let bMod : Fin n → ZMod (P.1 - 1) × ZMod (12 * n ^ 2 + 1) :=
        fun i => ((bsgsDlog P.1 g (inst.a i : ZMod P.1) : ZMod (P.1 - 1)),
          (valPos (u i) : ZMod (12 * n ^ 2 + 1)))
      let aliasRes := spAliasAlg c inst.a inst.t u P g ω_alias
      spAliasWork c inst.a inst.t P g ω_alias +
      checksumWork (groupSplitZModProd (P.1 - 1) (12 * n ^ 2 + 1)) bMod (12 * n ^ 2 + 1) ω_Q +
      ((12 * (n : ℝ) ^ 2 + 1) +
        ∑ s : Fin (12 * n ^ 2 + 1), ((n : ℝ) + 1) * ((aliasRes.2 s).card : ℝ))
  prelimWork n + spPreprocWork n P + phase45

lemma subsetProductWork_nonneg (c : ℕ) {n b : ℕ} (inst : SubsetProductInstance n b)
    (ω : SubsetProductCoins n) : 0 ≤ subsetProductWork c inst ω := by
  unfold subsetProductWork
  dsimp only
  refine add_nonneg (add_nonneg (prelimWork_nonneg n) (spPreprocWork_nonneg n ω.2.2.1)) ?_
  cases hopt : spPrimRootOpt inst.a inst.t ω.2.2.2.1 ω.2.2.1 with
  | none => exact le_rfl
  | some g =>
    dsimp only
    have h1 := spAliasWork_nonneg c inst.a inst.t ω.2.2.1 g ω.2.2.2.2.1
    have h2 := checksumWork_nonneg (groupSplitZModProd (ω.2.2.1.1 - 1) (12 * n ^ 2 + 1))
      (fun i => ((bsgsDlog ω.2.2.1.1 g (inst.a i : ZMod ω.2.2.1.1) : ZMod (ω.2.2.1.1 - 1)),
        (valPos (ω.1 i) : ZMod (12 * n ^ 2 + 1))))
      (12 * n ^ 2 + 1)
      (castChkCoins (mul_dvd_mul_right (sub_one_dvd_dyadicPrimeSubOneProd ω.2.2.1.2) _)
        ω.2.2.2.2.2)
    have h3 : (0 : ℝ) ≤ 12 * (n : ℝ) ^ 2 + 1 +
        ∑ s : Fin (12 * n ^ 2 + 1),
          ((n : ℝ) + 1) * (((spAliasAlg c inst.a inst.t ω.1 ω.2.2.1 g ω.2.2.2.2.1).2 s).card : ℝ) :=
      add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
    linarith

/-! ### Part 2: Deterministic Every-Execution Worst-Case Work Bound -/

private lemma spPreprocWork_le_exp :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, 40 ≤ n →
      ∀ (P : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)}),
        spPreprocWork n P ≤ C * (2 : ℝ) ^ ((48885 / 100000 : ℝ) * (n : ℝ)) := by
  obtain ⟨Cp, hCp, hpow⟩ := pow_le_const_mul_two_rpow 3
    (by norm_num : (0 : ℝ) < 48885 / 100000 - 2588 / 10000)
  refine ⟨600 * Cp, by positivity, fun {n} hn P => ?_⟩
  have hn40_R : (40 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1_le : (1 : ℝ) ≤ (n : ℝ) := by linarith
  have hPb := (dyadicPrimePool_bounds (aliasLp_ge_14 n) P.2).2.1
  have hLp := aliasLp_bounds hn
  have hsqrt_le : (Nat.sqrt P.1 : ℝ) ≤ 2 * (2 : ℝ) ^ ((2588 / 10000 : ℝ) * (n : ℝ)) := by
    have hsqN : (Nat.sqrt P.1) ^ 2 ≤ P.1 := by rw [sq]; exact Nat.sqrt_le P.1
    have hsqR : ((Nat.sqrt P.1 : ℝ)) ^ 2 ≤ (2 : ℝ) ^ (aliasLp n + 1) := by
      have h1 : ((Nat.sqrt P.1 : ℝ)) ^ 2 ≤ (P.1 : ℝ) := by exact_mod_cast hsqN
      have h2 : (P.1 : ℝ) ≤ (2 : ℝ) ^ (aliasLp n + 1) := by exact_mod_cast hPb.le
      exact h1.trans h2
    have hsq2 : (2 : ℝ) ^ (aliasLp n + 1) ≤
        (2 * (2 : ℝ) ^ ((2588 / 10000 : ℝ) * (n : ℝ))) ^ 2 := by
      have hrhs : (2 * (2 : ℝ) ^ ((2588 / 10000 : ℝ) * (n : ℝ))) ^ 2 =
          (2 : ℝ) ^ (2 + (5176 / 10000 : ℝ) * (n : ℝ)) := by
        rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
          show (2 : ℝ) ^ 2 = (2 : ℝ) ^ (2 : ℝ) by norm_num,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; push_cast; ring
      rw [hrhs, ← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      push_cast; linarith [hLp.2]
    nlinarith [hsqR.trans hsq2, Nat.cast_nonneg (α := ℝ) (Nat.sqrt P.1),
      Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) ((2588 / 10000 : ℝ) * (n : ℝ))]
  have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((2588 / 10000 : ℝ) * (n : ℝ)) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hsqrt1 : (Nat.sqrt P.1 : ℝ) + 1 ≤ 3 * (2 : ℝ) ^ ((2588 / 10000 : ℝ) * (n : ℝ)) := by
    linarith
  have hLp1 : (aliasLp n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith [hLp.2]
  have hn1 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
  have hprim : (primRootTrials n : ℝ) * ((aliasLp n : ℝ) + 1) ^ 2 ≤ 512 * (n : ℝ) ^ 3 := by
    unfold primRootTrials
    push_cast
    have hsq : ((aliasLp n : ℝ) + 1) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by
      have : (0 : ℝ) ≤ (aliasLp n : ℝ) + 1 := by positivity
      nlinarith
    nlinarith [sq_nonneg (n : ℝ)]
  have hbsgs : ((n : ℝ) + 1) * ((aliasLp n : ℝ) + 1) * (2 * ((Nat.sqrt P.1 : ℝ) + 1)) ≤
      24 * (n : ℝ) ^ 2 * (2 : ℝ) ^ ((2588 / 10000 : ℝ) * (n : ℝ)) := by
    have h1 : ((n : ℝ) + 1) * ((aliasLp n : ℝ) + 1) ≤ 4 * (n : ℝ) ^ 2 := by nlinarith
    have h2 : 2 * ((Nat.sqrt P.1 : ℝ) + 1) ≤ 6 * (2 : ℝ) ^ ((2588 / 10000 : ℝ) * (n : ℝ)) := by
      linarith
    have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
    linarith
  have hpoly_n3 : spPreprocWork n P ≤
      600 * (n : ℝ) ^ 3 * (2 : ℝ) ^ ((2588 / 10000 : ℝ) * (n : ℝ)) := by
    unfold spPreprocWork
    have hn_le_n3 : (n : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith
    have hn2_le_n3 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by nlinarith
    have h1_le_n3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith
    have h2sq : 2 * ((Nat.sqrt P.1 : ℝ) + 1) ≤
        6 * (n : ℝ) ^ 3 * (2 : ℝ) ^ ((2588 / 10000 : ℝ) * (n : ℝ)) := by
      have : (0 : ℝ) ≤ (2 : ℝ) ^ ((2588 / 10000 : ℝ) * (n : ℝ)) := by positivity
      nlinarith
    have hprim2 : (primRootTrials n : ℝ) * ((aliasLp n : ℝ) + 1) ^ 2 ≤
        512 * (n : ℝ) ^ 3 * (2 : ℝ) ^ ((2588 / 10000 : ℝ) * (n : ℝ)) := by
      have : (0 : ℝ) ≤ (n : ℝ) ^ 3 := by positivity
      nlinarith
    have hlin : (n : ℝ) + 1 ≤ 2 * (n : ℝ) ^ 3 * (2 : ℝ) ^ ((2588 / 10000 : ℝ) * (n : ℝ)) := by
      have : (0 : ℝ) ≤ (n : ℝ) ^ 3 := by positivity
      nlinarith
    have hbsgs2 : ((n : ℝ) + 1) * ((aliasLp n : ℝ) + 1) * (2 * ((Nat.sqrt P.1 : ℝ) + 1)) ≤
        24 * (n : ℝ) ^ 3 * (2 : ℝ) ^ ((2588 / 10000 : ℝ) * (n : ℝ)) := by
      have : (0 : ℝ) ≤ (2 : ℝ) ^ ((2588 / 10000 : ℝ) * (n : ℝ)) := by positivity
      nlinarith
    nlinarith
  have hcombine : (n : ℝ) ^ 3 * (2 : ℝ) ^ ((2588 / 10000 : ℝ) * (n : ℝ)) ≤
      Cp * (2 : ℝ) ^ ((48885 / 100000 : ℝ) * (n : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_right (hpow n) (by positivity :
      (0 : ℝ) ≤ (2 : ℝ) ^ ((2588 / 10000 : ℝ) * (n : ℝ)))
    refine h1.trans_eq ?_
    rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 2; ring
  nlinarith

/-- **Every-Execution Worst-Case Work Bound for Exact Subset Product (`O*(2^{0.48885 n})`,
ZERO Integer Factoring):**
For every `c : ℕ`, there exists `C > 0` such that for all `n >= 500`, all `b`, every worst-case
instance `inst : SubsetProductInstance n b`, and EVERY random coin tuple `ω : SubsetProductCoins n`,
`subsetProductWork c inst ω <= C * 2 ^ ((48885 / 100000) * n)`. -/
theorem subsetProductDecider_worstCase_work (c : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n b : ℕ}, 500 ≤ n →
      ∀ (inst : SubsetProductInstance n b) (ω : SubsetProductCoins n),
        subsetProductWork c inst ω ≤ C * (2 : ℝ) ^ ((48885 / 100000 : ℝ) * (n : ℝ)) := by
  obtain ⟨C_pre, hC_pre, hpre⟩ := prelimWork_le_exp
  obtain ⟨C_prp, hC_prp, hprp⟩ := spPreprocWork_le_exp
  obtain ⟨C_al, hC_al, hal⟩ := aliasWorkCap_le_exp c
  obtain ⟨C_chk, hC_chk, hchk⟩ := chkWorkCap_le_exp
  obtain ⟨C_poly, hC_poly, hpoly⟩ := pow_le_const_mul_two_rpow 2
    (by norm_num : (0 : ℝ) < 48885 / 100000)
  refine ⟨C_pre + C_prp + 2 * C_al + C_chk + 13 * C_poly, by positivity,
    fun {n b} hn inst ω => ?_⟩
  have h1_le : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hpow1 : (2 : ℝ) ^ ((488845 / 1000000 : ℝ) * (n : ℝ)) ≤
      (2 : ℝ) ^ ((48885 / 100000 : ℝ) * (n : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hpow2 : (2 : ℝ) ^ ((48884 / 100000 : ℝ) * (n : ℝ)) ≤
      (2 : ℝ) ^ ((48885 / 100000 : ℝ) * (n : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hpre_le : prelimWork n ≤ C_pre * (2 : ℝ) ^ ((48885 / 100000 : ℝ) * (n : ℝ)) :=
    (hpre n).trans (mul_le_mul_of_nonneg_left hpow1 hC_pre.le)
  have hprp_le : spPreprocWork n ω.2.2.1 ≤ C_prp * (2 : ℝ) ^ ((48885 / 100000 : ℝ) * (n : ℝ)) :=
    hprp (by omega) ω.2.2.1
  have hal_le : aliasWorkCap c n ≤ C_al * (2 : ℝ) ^ ((48885 / 100000 : ℝ) * (n : ℝ)) :=
    (hal n hn).trans (mul_le_mul_of_nonneg_left hpow1 hC_al.le)
  have hchk_le : chkWorkCap n (12 * n ^ 2 + 1) ≤
      C_chk * (2 : ℝ) ^ ((48885 / 100000 : ℝ) * (n : ℝ)) :=
    (hchk n (12 * n ^ 2 + 1) le_rfl).trans (mul_le_mul_of_nonneg_left hpow2 hC_chk.le)
  have h12_le : 12 * (n : ℝ) ^ 2 + 1 ≤
      13 * C_poly * (2 : ℝ) ^ ((48885 / 100000 : ℝ) * (n : ℝ)) := by
    have hsq : 12 * (n : ℝ) ^ 2 + 1 ≤ 13 * (n : ℝ) ^ 2 := by nlinarith
    have hp := hpoly n
    nlinarith
  unfold subsetProductWork
  dsimp only
  cases hopt : spPrimRootOpt inst.a inst.t ω.2.2.2.1 ω.2.2.1 with
  | none =>
    have hnn : (0 : ℝ) ≤ (2 * C_al + C_chk + 13 * C_poly) *
        (2 : ℝ) ^ ((48885 / 100000 : ℝ) * (n : ℝ)) := by positivity
    linarith
  | some g =>
    dsimp only
    have hsp_w := spAliasWork_le_cap c inst.a inst.t ω.2.2.1 g ω.2.2.2.2.1
    have hchk_w := checksumWork_le_cap (groupSplitZModProd (ω.2.2.1.1 - 1) (12 * n ^ 2 + 1))
      (fun i => ((bsgsDlog ω.2.2.1.1 g (inst.a i : ZMod ω.2.2.1.1) : ZMod (ω.2.2.1.1 - 1)),
        (valPos (ω.1 i) : ZMod (12 * n ^ 2 + 1))))
      (12 * n ^ 2 + 1)
      (castChkCoins (mul_dvd_mul_right (sub_one_dvd_dyadicPrimeSubOneProd ω.2.2.1.2) _)
        ω.2.2.2.2.2)
    have hcard_w := spAliasAlg_card_sum_le_cap c inst.a inst.t ω.1 ω.2.2.1 g ω.2.2.2.2.1
    linarith

/-! ### Part 3: Helper Probability & Structural Lemmas on `SubsetProductCoins n` -/

private lemma sp_badIso_prob_le {n b : ℕ} (hn : 1 ≤ n) (inst : SubsetProductInstance n b) :
    unifProb (fun ω : SubsetProductCoins n =>
      SubsetProductHasSolution inst = true ∧
      ¬ hasUniqueMin valPos
          (Finset.univ.filter fun x : Fin n → Bool =>
            ∏ i ∈ boolEquivFinset n x, inst.a i = inst.t) ω.1) ≤ 1 / 12 := by
  classical
  rw [unifProb_prod_fst (Ω₁ := Fin n → Fin (12 * n)) (fun u =>
    SubsetProductHasSolution inst = true ∧
    ¬ hasUniqueMin valPos
        (Finset.univ.filter fun x : Fin n → Bool =>
          ∏ i ∈ boolEquivFinset n x, inst.a i = inst.t) u)]
  by_cases hsol : SubsetProductHasSolution inst = true
  · have hF : (Finset.univ.filter fun x : Fin n → Bool =>
        ∏ i ∈ boolEquivFinset n x, inst.a i = inst.t).Nonempty := by
      rw [SubsetProductHasSolution_def, decide_eq_true_eq] at hsol
      rcases hsol with ⟨I, hI⟩
      refine ⟨(boolEquivFinset n).symm I, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      rw [(boolEquivFinset n).apply_symm_apply I]; exact hI
    have hmvv := mvv_isolation_prob_twelve_n (n := n) (W := 12 * n) (by omega) le_rfl
      valPos_injective hF
    have hprob_eq : unifProb (fun u : Fin n → Fin (12 * n) =>
        hasUniqueMin valPos (Finset.univ.filter fun x : Fin n → Bool =>
          ∏ i ∈ boolEquivFinset n x, inst.a i = inst.t) u) =
        (((Finset.univ : Finset (Fin n → Fin (12 * n))).filter (hasUniqueMin valPos
          (Finset.univ.filter fun x : Fin n → Bool =>
            ∏ i ∈ boolEquivFinset n x, inst.a i = inst.t))).card : ℝ) /
          ((12 * n : ℕ) : ℝ) ^ n := by
      rw [unifProb_eq_card_div, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
    have hcompl := unifProb_compl (fun u : Fin n → Fin (12 * n) =>
      hasUniqueMin valPos (Finset.univ.filter fun x : Fin n → Bool =>
        ∏ i ∈ boolEquivFinset n x, inst.a i = inst.t) u)
    have hsub : unifProb (fun u : Fin n → Fin (12 * n) =>
        SubsetProductHasSolution inst = true ∧
        ¬ hasUniqueMin valPos (Finset.univ.filter fun x : Fin n → Bool =>
          ∏ i ∈ boolEquivFinset n x, inst.a i = inst.t) u) ≤
        unifProb (fun u : Fin n → Fin (12 * n) =>
          ¬ hasUniqueMin valPos (Finset.univ.filter fun x : Fin n → Bool =>
            ∏ i ∈ boolEquivFinset n x, inst.a i = inst.t) u) :=
      unifProb_mono fun _ h => h.2
    linarith
  · have hz : unifProb (fun u : Fin n → Fin (12 * n) =>
        SubsetProductHasSolution inst = true ∧
        ¬ hasUniqueMin valPos (Finset.univ.filter fun x : Fin n → Bool =>
          ∏ i ∈ boolEquivFinset n x, inst.a i = inst.t) u) = 0 :=
      (unifProb_congr fun _ => ⟨fun h => absurd h.1 hsol, False.elim⟩).trans unifProb_false
    rw [hz]; norm_num

private lemma sp_badPrimRoot_prob_le {n : ℕ} (hn40 : 40 ≤ n) :
    unifProb (fun ω : SubsetProductCoins n =>
      isPrimRoot ω.2.2.1.1 (spSelectedPrimRoot ω.2.2.1 ω.2.2.2.1) ≠ true) ≤ 1 / 192 := by
  classical
  rw [unifProb_prod_snd (Ω₁ := Fin n → Fin (12 * n)) (fun (r : Equiv.Perm (Fin n) ×
      {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)} ×
      (Fin (primRootTrials n) → Fin (dyadicPrimeSubOneProd (aliasLp n))) × AliasCoins n ×
      ChkCoins (dyadicPrimeSubOneProd (aliasLp n) * (12 * n ^ 2 + 1)) n) =>
    isPrimRoot r.2.1.1 (spSelectedPrimRoot r.2.1 r.2.2.1) ≠ true)]
  rw [unifProb_prod_snd (Ω₁ := Equiv.Perm (Fin n)) (fun (r :
      {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)} ×
      (Fin (primRootTrials n) → Fin (dyadicPrimeSubOneProd (aliasLp n))) × AliasCoins n ×
      ChkCoins (dyadicPrimeSubOneProd (aliasLp n) * (12 * n ^ 2 + 1)) n) =>
    isPrimRoot r.1.1 (spSelectedPrimRoot r.1 r.2.1) ≠ true)]
  rw [unifProb_prod (fun P (r : (Fin (primRootTrials n) → Fin (dyadicPrimeSubOneProd (aliasLp n))) ×
      AliasCoins n × ChkCoins (dyadicPrimeSubOneProd (aliasLp n) * (12 * n ^ 2 + 1)) n) =>
    isPrimRoot P.1 (spSelectedPrimRoot P r.1) ≠ true)]
  refine (unifAvg_le_of_pointwise fun P => ?_).trans (unifAvg_const _).le
  rw [unifProb_prod_fst (Ω₁ := Fin (primRootTrials n) → Fin (dyadicPrimeSubOneProd (aliasLp n)))
    (fun gCoins => isPrimRoot P.1 (spSelectedPrimRoot P gCoins) ≠ true)]
  have hPb := dyadicPrimePool_bounds (aliasLp_ge_14 n) P.2
  have hfail := findPrimRoot_fail_prob_le (P := P.1) (L := aliasLp n) (R := primRootTrials n)
    (M := dyadicPrimeSubOneProd (aliasLp n)) hPb.2.2 hPb.2.1
    (dyadicPrimeSubOneProd_pos (aliasLp n)) (sub_one_dvd_dyadicPrimeSubOneProd P.2)
  refine hfail.trans ?_
  have hLp_le : (aliasLp n : ℝ) + 1 ≤ (n : ℝ) + 1 := by
    have hnR : (40 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn40
    linarith [(aliasLp_bounds hn40).2]
  have hratio : -(primRootTrials n : ℝ) / ((aliasLp n : ℝ) + 1) ≤ -64 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (aliasLp n : ℝ) + 1)]
    unfold primRootTrials; push_cast; linarith
  have hexp64 : Real.exp (-64 : ℝ) ≤ 1 / 192 := by
    have h32 : (33 : ℝ) ≤ Real.exp 32 := by linarith [Real.add_one_le_exp (32 : ℝ)]
    have h64 : (192 : ℝ) ≤ Real.exp 64 := by
      have he : (Real.exp 32) ^ 2 = Real.exp 64 := by rw [sq, ← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (32 : ℝ)]
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h64
  exact (Real.exp_le_exp.mpr hratio).trans hexp64

private lemma sp_prime_size_bounds {n Q₀ : ℕ} (hn40 : 40 ≤ n) (hQ₀ : 2 * Q₀ ≤ n)
    (P : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)}) :
    Q₀ ≤ (P.1 - 1) * (12 * n ^ 2 + 1) ∧
    (2 : ℝ) ^ (certBEta * (n : ℝ)) ≤
      (Fintype.card (ZMod (P.1 - 1) × ZMod (12 * n ^ 2 + 1)) : ℝ) ∧
    (Fintype.card (ZMod (P.1 - 1) × ZMod (12 * n ^ 2 + 1)) : ℝ) ≤
      4 * (12 * (n : ℝ) ^ 2 + 1) * (2 : ℝ) ^ (certBEta * (n : ℝ)) ∧
    (2 : ℝ) ^ (certBTau * (n : ℝ)) ≤ ((P.1 - 1 : ℕ) : ℝ) := by
  have hPb := dyadicPrimePool_bounds (aliasLp_ge_14 n) P.2
  have hLp := aliasLp_bounds hn40
  have h2Lp_le_Pm1 : 2 ^ aliasLp n ≤ P.1 - 1 := by omega
  have h2Lp_ge_eta : (2 : ℝ) ^ (certBEta * (n : ℝ)) ≤ (2 : ℝ) ^ (aliasLp n) := by
    rw [← Real.rpow_natCast, certBEta_eq]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hLp.1.le
  have hPm1_ge : (2 : ℝ) ^ (certBEta * (n : ℝ)) ≤ ((P.1 - 1 : ℕ) : ℝ) :=
    h2Lp_ge_eta.trans (by exact_mod_cast h2Lp_le_Pm1)
  have hQ₀_le : Q₀ ≤ (P.1 - 1) * (12 * n ^ 2 + 1) := by
    have hLp_ge : Q₀ ≤ aliasLp n := by
      have h1 : (Q₀ : ℝ) ≤ (51759 / 100000 : ℝ) * (n : ℝ) := by
        have : (2 : ℝ) * (Q₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hQ₀
        linarith
      have : (Q₀ : ℝ) < (aliasLp n : ℝ) := lt_of_le_of_lt h1 hLp.1
      exact_mod_cast this.le
    have hPm1 : Q₀ ≤ P.1 - 1 :=
      le_trans (le_trans hLp_ge (Nat.lt_two_pow_self (n := aliasLp n)).le) h2Lp_le_Pm1
    exact le_trans hPm1 (Nat.le_mul_of_pos_right _ (by omega))
  have hcard : (Fintype.card (ZMod (P.1 - 1) × ZMod (12 * n ^ 2 + 1)) : ℝ) =
      ((P.1 - 1 : ℕ) : ℝ) * (12 * (n : ℝ) ^ 2 + 1) := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul]
    push_cast; rfl
  have hlb : (2 : ℝ) ^ (certBEta * (n : ℝ)) ≤
      ((P.1 - 1 : ℕ) : ℝ) * (12 * (n : ℝ) ^ 2 + 1) := by
    have h12 : (1 : ℝ) ≤ 12 * (n : ℝ) ^ 2 + 1 := by nlinarith [sq_nonneg (n : ℝ)]
    have hpos : (0 : ℝ) ≤ ((P.1 - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hub : ((P.1 - 1 : ℕ) : ℝ) * (12 * (n : ℝ) ^ 2 + 1) ≤
      4 * (12 * (n : ℝ) ^ 2 + 1) * (2 : ℝ) ^ (certBEta * (n : ℝ)) := by
    have hPm1_lt : ((P.1 - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (aliasLp n + 1) := by
      have h1 : P.1 - 1 ≤ 2 ^ (aliasLp n + 1) := (Nat.sub_le P.1 1).trans hPb.2.1.le
      exact_mod_cast h1
    have h4 : (2 : ℝ) ^ (aliasLp n + 1) ≤ 4 * (2 : ℝ) ^ (certBEta * (n : ℝ)) := by
      rw [← Real.rpow_natCast, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), certBEta_eq]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      push_cast; linarith [hLp.2]
    have hnn : (0 : ℝ) ≤ 12 * (n : ℝ) ^ 2 + 1 := by positivity
    nlinarith
  have htau : (2 : ℝ) ^ (certBTau * (n : ℝ)) ≤ ((P.1 - 1 : ℕ) : ℝ) := by
    refine le_trans ?_ hPm1_ge
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    rw [certBTau_eq, certBEta_eq]
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  exact ⟨hQ₀_le, hcard ▸ hlb, hcard ▸ hub, htau⟩

private lemma sp_dlog_eq_of_prod_eq {n : ℕ} (a : Fin n → ℕ) (t : ℕ)
    (P : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)}) (g : ZMod P.1)
    (hpr : isPrimRoot P.1 g = true) (hndvd_a : ∀ i, ¬ P.1 ∣ a i) (hndvd_t : ¬ P.1 ∣ t)
    {I : Finset (Fin n)} (hprod : ∏ i ∈ I, a i = t) :
    ∑ i ∈ I, (bsgsDlog P.1 g (a i : ZMod P.1) : ZMod (P.1 - 1)) =
      (bsgsDlog P.1 g (t : ZMod P.1) : ZMod (P.1 - 1)) := by
  obtain ⟨hg0, hord⟩ := (isPrimRoot_iff_orderOf (P := P.1) g).mp hpr
  have hPm : 0 < P.1 - 1 := Nat.sub_pos_of_lt (dyadicPrimePool_prime P.2).one_lt
  set u : (ZMod P.1)ˣ := Units.mk0 g hg0
  have hu_pow : u ^ (P.1 - 1) = 1 := by
    ext; simp only [Units.val_pow_eq_pow_val, Units.val_one]; exact ZMod.pow_card_sub_one_eq_one hg0
  have hu_mod : ∀ m : ℕ, u ^ (m % (P.1 - 1)) = u ^ m := fun m => by
    conv_rhs => rw [← Nat.div_add_mod m (P.1 - 1)]
    rw [pow_add, pow_mul, hu_pow, one_pow, one_mul]
  have hdlog : ∀ i, g ^ bsgsDlog P.1 g (a i : ZMod P.1) = (a i : ZMod P.1) := fun i =>
    (bsgsDlog_spec hpr (fun hz => hndvd_a i ((ZMod.natCast_eq_zero_iff (a i) P.1).mp hz))).1
  have hrho : g ^ bsgsDlog P.1 g (t : ZMod P.1) = (t : ZMod P.1) :=
    (bsgsDlog_spec hpr (fun hz => hndvd_t ((ZMod.natCast_eq_zero_iff t P.1).mp hz))).1
  have hpow_eq : u ^ (∑ i ∈ I, bsgsDlog P.1 g (a i : ZMod P.1)) =
      u ^ (bsgsDlog P.1 g (t : ZMod P.1)) := by
    ext
    simp only [Units.val_pow_eq_pow_val, u, Units.val_mk0]
    rw [← Finset.prod_pow_eq_pow_sum]
    have h1 : ∏ i ∈ I, g ^ bsgsDlog P.1 g (a i : ZMod P.1) = ∏ i ∈ I, (a i : ZMod P.1) :=
      Finset.prod_congr rfl fun i _ => hdlog i
    rw [h1, ← Nat.cast_prod, hprod, hrho]
  have hmod_eq : (∑ i ∈ I, bsgsDlog P.1 g (a i : ZMod P.1)) % (P.1 - 1) =
      (bsgsDlog P.1 g (t : ZMod P.1)) % (P.1 - 1) := by
    have he1 : (∑ i ∈ I, bsgsDlog P.1 g (a i : ZMod P.1)) % (P.1 - 1) < orderOf u := by
      rw [hord]; exact Nat.mod_lt _ hPm
    have he2 : (bsgsDlog P.1 g (t : ZMod P.1)) % (P.1 - 1) < orderOf u := by
      rw [hord]; exact Nat.mod_lt _ hPm
    exact pow_injOn_Iio_orderOf he1 he2 (by dsimp only; rw [hu_mod, hu_mod, hpow_eq])
  rw [← Nat.cast_sum, ZMod.natCast_eq_natCast_iff]
  exact hmod_eq

private lemma sp_good_coin_correct (c : ℕ) {n b : ℕ} (inst : SubsetProductInstance n b)
    (ht1 : 1 ≤ inst.t) (ht : inst.t ≤ ∏ i : Fin n, inst.a i) (ω : SubsetProductCoins n)
    (hIso : ¬ (SubsetProductHasSolution inst = true ∧
      ¬ hasUniqueMin valPos
          (Finset.univ.filter fun x : Fin n → Bool =>
            ∏ i ∈ boolEquivFinset n x, inst.a i = inst.t) ω.1))
    (hGP : spGoodPrime inst.a inst.t ω.2.2.1)
    (hPR : isPrimRoot ω.2.2.1.1 (spSelectedPrimRoot ω.2.2.1 ω.2.2.2.1) = true)
    (hAW : ¬ (spAliasAlg c inst.a inst.t ω.1 ω.2.2.1
      (spSelectedPrimRoot ω.2.2.1 ω.2.2.2.1) ω.2.2.2.2.1).1 = true)
    (hAM : ¬ (∃ s : Fin (12 * n ^ 2 + 1), ∃ I : Finset (Fin n),
      ∑ i ∈ I, (bsgsDlog ω.2.2.1.1 (spSelectedPrimRoot ω.2.2.1 ω.2.2.2.1)
          (inst.a i : ZMod ω.2.2.1.1) : ZMod (ω.2.2.1.1 - 1)) =
        (bsgsDlog ω.2.2.1.1 (spSelectedPrimRoot ω.2.2.1 ω.2.2.2.1)
          (inst.t : ZMod ω.2.2.1.1) : ZMod (ω.2.2.1.1 - 1)) ∧
      ∑ i ∈ I, valPos (ω.1 i) = s.val ∧
      ∏ i ∈ I, inst.a i ≠ inst.t ∧
      I ∉ spAliasRawOut inst.a inst.t ω.1 ω.2.2.1
        (spSelectedPrimRoot ω.2.2.1 ω.2.2.2.1) ω.2.2.2.2.1 s))
    (hChk : ¬ ((checksumAlg (groupSplitZModProd (ω.2.2.1.1 - 1) (12 * n ^ 2 + 1))
        (fun i => ((bsgsDlog ω.2.2.1.1 (spSelectedPrimRoot ω.2.2.1 ω.2.2.2.1)
          (inst.a i : ZMod ω.2.2.1.1) : ZMod (ω.2.2.1.1 - 1)),
          (valPos (ω.1 i) : ZMod (12 * n ^ 2 + 1))))
        (fun s : Fin (12 * n ^ 2 + 1) =>
          ((bsgsDlog ω.2.2.1.1 (spSelectedPrimRoot ω.2.2.1 ω.2.2.2.1)
            (inst.t : ZMod ω.2.2.1.1) : ZMod (ω.2.2.1.1 - 1)),
            (s.val : ZMod (12 * n ^ 2 + 1))))
        (castChkCoins (mul_dvd_mul_right (sub_one_dvd_dyadicPrimeSubOneProd ω.2.2.1.2) _)
          ω.2.2.2.2.2)).1 = true ∨
      ∃ s : Fin (12 * n ^ 2 + 1), (1 / 4 : ℝ) ≤
        ‖(checksumAlg (groupSplitZModProd (ω.2.2.1.1 - 1) (12 * n ^ 2 + 1))
          (fun i => ((bsgsDlog ω.2.2.1.1 (spSelectedPrimRoot ω.2.2.1 ω.2.2.2.1)
            (inst.a i : ZMod ω.2.2.1.1) : ZMod (ω.2.2.1.1 - 1)),
            (valPos (ω.1 i) : ZMod (12 * n ^ 2 + 1))))
          (fun s : Fin (12 * n ^ 2 + 1) =>
            ((bsgsDlog ω.2.2.1.1 (spSelectedPrimRoot ω.2.2.1 ω.2.2.2.1)
              (inst.t : ZMod ω.2.2.1.1) : ZMod (ω.2.2.1.1 - 1)),
              (s.val : ZMod (12 * n ^ 2 + 1))))
          (castChkCoins (mul_dvd_mul_right (sub_one_dvd_dyadicPrimeSubOneProd ω.2.2.1.2) _)
            ω.2.2.2.2.2)).2 s -
          binChecksum
            (fun i => ((bsgsDlog ω.2.2.1.1 (spSelectedPrimRoot ω.2.2.1 ω.2.2.2.1)
              (inst.a i : ZMod ω.2.2.1.1) : ZMod (ω.2.2.1.1 - 1)),
              (valPos (ω.1 i) : ZMod (12 * n ^ 2 + 1))))
            (castChkCoins (mul_dvd_mul_right (sub_one_dvd_dyadicPrimeSubOneProd ω.2.2.1.2) _)
              ω.2.2.2.2.2).1
            ((bsgsDlog ω.2.2.1.1 (spSelectedPrimRoot ω.2.2.1 ω.2.2.2.1)
              (inst.t : ZMod ω.2.2.1.1) : ZMod (ω.2.2.1.1 - 1)),
              (s.val : ZMod (12 * n ^ 2 + 1)))‖)) :
    subsetProductDecider c inst ω = SubsetProductHasSolution inst := by
  classical
  rcases ω with ⟨u, σ_pre, P, gCoins, ω_alias, ω_chk⟩
  dsimp only at hIso hGP hPR hAW hAM hChk
  unfold subsetProductDecider
  dsimp only
  set g := spSelectedPrimRoot P gCoins
  have hGP' := (spGoodPrime_iff inst.a inst.t P).mp hGP
  have hopt_some : spPrimRootOpt inst.a inst.t gCoins P = some g := by
    unfold spPrimRootOpt
    simp [g, hGP'.1, hGP'.2.1, hPR]
  have hnottriv : ¬ (inst.t = 0 ∨ ∏ i : Fin n, inst.a i < inst.t) := by omega
  simp only [hnottriv, ↓reduceIte]
  cases hpre : prelimSubsetProductDP inst.a inst.t σ_pre with
  | some ans =>
    rw [SubsetProductHasSolution_def]
    exact prelimSubsetProductDP_sound inst.a inst.t σ_pre hpre
  | none =>
    simp only [hopt_some]
    have hAW_f : (spAliasAlg c inst.a inst.t u P g ω_alias).1 = false := by
      cases hb : (spAliasAlg c inst.a inst.t u P g ω_alias).1
      · rfl
      · exact absurd hb hAW
    push Not at hChk
    set hdvd := mul_dvd_mul_right (sub_one_dvd_dyadicPrimeSubOneProd P.2) (12 * n ^ 2 + 1)
    set ω_Q := castChkCoins hdvd ω_chk
    set bMod : Fin n → ZMod (P.1 - 1) × ZMod (12 * n ^ 2 + 1) :=
      fun i => ((bsgsDlog P.1 g (inst.a i : ZMod P.1) : ZMod (P.1 - 1)),
        (valPos (u i) : ZMod (12 * n ^ 2 + 1)))
    set ρMod : Fin (12 * n ^ 2 + 1) → ZMod (P.1 - 1) × ZMod (12 * n ^ 2 + 1) :=
      fun s => ((bsgsDlog P.1 g (inst.t : ZMod P.1) : ZMod (P.1 - 1)),
        (s.val : ZMod (12 * n ^ 2 + 1)))
    have hChk_f : (checksumAlg (groupSplitZModProd (P.1 - 1) (12 * n ^ 2 + 1))
        bMod ρMod ω_Q).1 = false := by
      cases hb : (checksumAlg (groupSplitZModProd (P.1 - 1) (12 * n ^ 2 + 1)) bMod ρMod ω_Q).1
      · rfl
      · exact absurd hb hChk.1
    simp only [hAW_f, hChk_f, Bool.false_eq_true, ↓reduceIte]
    let ExactSol : Fin (12 * n ^ 2 + 1) → Finset (Finset (Fin n)) := fun s =>
      Finset.univ.filter fun I : Finset (Fin n) =>
        (∏ i ∈ I, inst.a i = inst.t) ∧ ∑ i ∈ I, valPos (u i) = s.val
    have hmod2_iff : ∀ (I : Finset (Fin n)) (s : Fin (12 * n ^ 2 + 1)),
        (∑ i ∈ I, (valPos (u i) : ZMod (12 * n ^ 2 + 1)) = (s.val : ZMod (12 * n ^ 2 + 1))) ↔
        ∑ i ∈ I, valPos (u i) = s.val := fun I s => by
      rw [← Nat.cast_sum, ZMod.natCast_eq_natCast_iff]
      have hsum_lt : ∑ i ∈ I, valPos (u i) < 12 * n ^ 2 + 1 := by
        have := sum_valPos_le u I; nlinarith
      rw [Nat.ModEq, Nat.mod_eq_of_lt hsum_lt, Nat.mod_eq_of_lt s.isLt]
    have hSub : ∀ s, ExactSol s ⊆ Finset.univ.filter fun I : Finset (Fin n) =>
        ∑ i ∈ I, bMod i = ρMod s := fun s I hI => by
      obtain ⟨hprod, hsu⟩ := (Finset.mem_filter.mp hI).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ I, ?_⟩
      ext
      · simp only [Prod.fst_sum, bMod, ρMod]
        exact sp_dlog_eq_of_prod_eq inst.a inst.t P g hPR hGP'.1 hGP'.2.1 hprod
      · simp only [Prod.snd_sum, bMod, ρMod]
        exact (hmod2_iff I s).mpr hsu
    have hAlias : ∀ s, (spAliasAlg c inst.a inst.t u P g ω_alias).2 s =
        (Finset.univ.filter fun I : Finset (Fin n) => ∑ i ∈ I, bMod i = ρMod s) \ ExactSol s := by
      intro s
      ext I
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, ExactSol]
      constructor
      · intro hmem
        obtain ⟨hd, hsu, hne⟩ := spAliasAlg_sound c inst.a inst.hapos inst.t u P g ω_alias hAW_f
          s hmem
        refine ⟨?_, fun h => hne h.1⟩
        ext
        · simp only [Prod.fst_sum, bMod, ρMod]; exact hd
        · simp only [Prod.snd_sum, bMod, ρMod]; exact (hmod2_iff I s).mpr hsu
      · rintro ⟨hmod, hnot⟩
        have hd : ∑ i ∈ I, (bsgsDlog P.1 g (inst.a i : ZMod P.1) : ZMod (P.1 - 1)) =
            (bsgsDlog P.1 g (inst.t : ZMod P.1) : ZMod (P.1 - 1)) := by
          have := congrArg Prod.fst hmod; simpa only [Prod.fst_sum, bMod, ρMod] using this
        have hsu : ∑ i ∈ I, valPos (u i) = s.val := by
          have := congrArg Prod.snd hmod
          simp only [Prod.snd_sum, bMod, ρMod] at this
          exact (hmod2_iff I s).mp this
        have hne : ∏ i ∈ I, inst.a i ≠ inst.t := fun heq => hnot ⟨heq, hsu⟩
        rw [spAliasAlg_out_of_not_aborted c inst.a inst.t u P g ω_alias hAW_f]
        by_contra hnot_mem
        exact hAM ⟨s, I, hd, hsu, hne, hnot_mem⟩
    have hdec := decisionFromEst_correct bMod ρMod ω_Q.1 ExactSol
      (spAliasAlg c inst.a inst.t u P g ω_alias).2
      (checksumAlg (groupSplitZModProd (P.1 - 1) (12 * n ^ 2 + 1)) bMod ρMod ω_Q).2
      hSub hAlias hChk.2
    cases hsol : SubsetProductHasSolution inst with
    | false =>
      refine hdec.1 fun s => ?_
      ext I
      simp only [ExactSol, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      intro hI
      rw [SubsetProductHasSolution_def, decide_eq_false_iff_not] at hsol
      exact hsol ⟨I, hI.1⟩
    | true =>
      have huniq : hasUniqueMin valPos
          (Finset.univ.filter fun x : Fin n → Bool =>
            ∏ i ∈ boolEquivFinset n x, inst.a i = inst.t) u := by
        by_contra hnot; exact hIso ⟨hsol, hnot⟩
      obtain ⟨sNat, hsLe, I₀, hI₀_ex, hI₀_u⟩ := subsetProduct_isolated_target inst.a u inst.t huniq
      let s₀ : Fin (12 * n ^ 2 + 1) := ⟨sNat, by nlinarith⟩
      refine hdec.2 ⟨s₀, ?_⟩
      have heq_sing : ExactSol s₀ = {I₀} := by
        ext J
        simp only [ExactSol, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, s₀]
        exact ⟨fun hJ => hI₀_u J hJ, fun hJ => hJ ▸ hI₀_ex⟩
      rw [heq_sing, Finset.card_singleton]

/-! ### Part 4: Flagship Worst-Case Exact Subset Product Correctness (`>= 5 / 6`) -/

private noncomputable def spOptRawWork {n : ℕ} (a : Fin n → ℕ) (t : ℕ)
    (gCoins : Fin (primRootTrials n) → Fin (dyadicPrimeSubOneProd (aliasLp n)))
    (P : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)}) (ω_al : AliasCoins n) : ℝ :=
  match spPrimRootOpt a t gCoins P with
  | none => 0
  | some g => spAliasRawWork a t P g ω_al

private lemma sp_badAliasWork_prob_le (c : ℕ) {n b : ℕ} (hn500 : 500 ≤ n) (hb : b ≤ n ^ c)
    (inst : SubsetProductInstance n b) (ht : inst.t ≤ ∏ i : Fin n, inst.a i) :
    unifProb (fun ω : SubsetProductCoins n =>
      aliasWorkCap c n < spOptRawWork inst.a inst.t ω.2.2.2.1 ω.2.2.1 ω.2.2.2.2.1) ≤ 1 / 48 := by
  classical
  let eSplit : SubsetProductCoins n ≃
      ((Fin n → Fin (12 * n)) × Equiv.Perm (Fin n) ×
        (Fin (primRootTrials n) → Fin (dyadicPrimeSubOneProd (aliasLp n))) ×
        ChkCoins (dyadicPrimeSubOneProd (aliasLp n) * (12 * n ^ 2 + 1)) n) ×
      ({p : ℕ // p ∈ dyadicPrimePool (aliasLp n)} × AliasCoins n) :=
    { toFun := fun ω => ((ω.1, ω.2.1, ω.2.2.2.1, ω.2.2.2.2.2), (ω.2.2.1, ω.2.2.2.2.1))
      invFun := fun y => (y.1.1, y.1.2.1, y.2.1, y.1.2.2.1, y.2.2, y.1.2.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← unifProb_equiv eSplit.symm]
  change unifProb (fun y : ((Fin n → Fin (12 * n)) × Equiv.Perm (Fin n) ×
        (Fin (primRootTrials n) → Fin (dyadicPrimeSubOneProd (aliasLp n))) ×
        ChkCoins (dyadicPrimeSubOneProd (aliasLp n) * (12 * n ^ 2 + 1)) n) ×
      ({p : ℕ // p ∈ dyadicPrimePool (aliasLp n)} × AliasCoins n) =>
    aliasWorkCap c n < spOptRawWork inst.a inst.t y.1.2.2.1 y.2.1 y.2.2) ≤ 1 / 48
  rw [unifProb_prod (fun (ctx : (Fin n → Fin (12 * n)) × Equiv.Perm (Fin n) ×
        (Fin (primRootTrials n) → Fin (dyadicPrimeSubOneProd (aliasLp n))) ×
        ChkCoins (dyadicPrimeSubOneProd (aliasLp n) * (12 * n ^ 2 + 1)) n)
      (p : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)} × AliasCoins n) =>
    aliasWorkCap c n < spOptRawWork inst.a inst.t ctx.2.2.1 p.1 p.2)]
  refine (unifAvg_le_of_pointwise fun ⟨u, σ_pre, gCoins, ω_chk⟩ => ?_).trans (unifAvg_const _).le
  have hsp := spAlias_workCap_fail_prob_le c hn500 hb inst.a inst.hapos inst.ha inst.t ht
    (spPrimRootOpt inst.a inst.t gCoins) (spPrimRootOpt_spec inst.a inst.t gCoins)
  refine le_trans (le_of_eq ?_) hsp
  exact unifProb_congr fun p => by
    unfold spOptRawWork
    cases spPrimRootOpt inst.a inst.t gCoins p.1 <;> rfl

private lemma sp_badChk_prob_le {n b Q₀ : ℕ} (hn40 : 40 ≤ n) (hn_Q₀ : 2 * Q₀ ≤ n)
    (inst : SubsetProductInstance n b)
    (hchk : ∀ (P : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)}) (g : ZMod P.1)
        (u : Fin n → Fin (12 * n)),
      Q₀ ≤ (P.1 - 1) * (12 * n ^ 2 + 1) →
      (2 : ℝ) ^ (certBEta * (n : ℝ)) ≤
        (Fintype.card (ZMod (P.1 - 1) × ZMod (12 * n ^ 2 + 1)) : ℝ) →
      (Fintype.card (ZMod (P.1 - 1) × ZMod (12 * n ^ 2 + 1)) : ℝ) ≤
        4 * (12 * (n : ℝ) ^ 2 + 1) * (2 : ℝ) ^ (certBEta * (n : ℝ)) →
      (2 : ℝ) ^ (certBTau * (n : ℝ)) ≤ ((P.1 - 1 : ℕ) : ℝ) →
      unifProb (fun ω_Q : ChkCoins ((P.1 - 1) * (12 * n ^ 2 + 1)) n =>
        let bMod : Fin n → ZMod (P.1 - 1) × ZMod (12 * n ^ 2 + 1) :=
          fun i => ((bsgsDlog P.1 g (inst.a i : ZMod P.1) : ZMod (P.1 - 1)),
            (valPos (u i) : ZMod (12 * n ^ 2 + 1)))
        let ρMod : Fin (12 * n ^ 2 + 1) → ZMod (P.1 - 1) × ZMod (12 * n ^ 2 + 1) :=
          fun s => ((bsgsDlog P.1 g (inst.t : ZMod P.1) : ZMod (P.1 - 1)),
            (s.val : ZMod (12 * n ^ 2 + 1)))
        (checksumAlg (groupSplitZModProd (P.1 - 1) (12 * n ^ 2 + 1)) bMod ρMod ω_Q).1 = true ∨
        ∃ s : Fin (12 * n ^ 2 + 1), (1 / 4 : ℝ) ≤
          ‖(checksumAlg (groupSplitZModProd (P.1 - 1) (12 * n ^ 2 + 1)) bMod ρMod ω_Q).2 s -
            binChecksum bMod ω_Q.1 (ρMod s)‖) ≤ 1 / 32) :
    unifProb (fun ω : SubsetProductCoins n =>
      let P := ω.2.2.1
      let g := spSelectedPrimRoot P ω.2.2.2.1
      let ω_Q := castChkCoins (mul_dvd_mul_right (sub_one_dvd_dyadicPrimeSubOneProd P.2) _)
        ω.2.2.2.2.2
      let bMod : Fin n → ZMod (P.1 - 1) × ZMod (12 * n ^ 2 + 1) :=
        fun i => ((bsgsDlog P.1 g (inst.a i : ZMod P.1) : ZMod (P.1 - 1)),
          (valPos (ω.1 i) : ZMod (12 * n ^ 2 + 1)))
      let ρMod : Fin (12 * n ^ 2 + 1) → ZMod (P.1 - 1) × ZMod (12 * n ^ 2 + 1) :=
        fun s => ((bsgsDlog P.1 g (inst.t : ZMod P.1) : ZMod (P.1 - 1)),
          (s.val : ZMod (12 * n ^ 2 + 1)))
      (checksumAlg (groupSplitZModProd (P.1 - 1) (12 * n ^ 2 + 1)) bMod ρMod ω_Q).1 = true ∨
      ∃ s : Fin (12 * n ^ 2 + 1), (1 / 4 : ℝ) ≤
        ‖(checksumAlg (groupSplitZModProd (P.1 - 1) (12 * n ^ 2 + 1)) bMod ρMod ω_Q).2 s -
          binChecksum bMod ω_Q.1 (ρMod s)‖) ≤ 1 / 32 := by
  classical
  let eChk : SubsetProductCoins n ≃
      ((Fin n → Fin (12 * n)) × Equiv.Perm (Fin n) ×
        {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)} ×
        (Fin (primRootTrials n) → Fin (dyadicPrimeSubOneProd (aliasLp n))) × AliasCoins n) ×
      ChkCoins (dyadicPrimeSubOneProd (aliasLp n) * (12 * n ^ 2 + 1)) n :=
    { toFun := fun ω => ((ω.1, ω.2.1, ω.2.2.1, ω.2.2.2.1, ω.2.2.2.2.1), ω.2.2.2.2.2)
      invFun := fun y => (y.1.1, y.1.2.1, y.1.2.2.1, y.1.2.2.2.1, y.1.2.2.2.2, y.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← unifProb_equiv eChk.symm]
  change unifProb (fun y : ((Fin n → Fin (12 * n)) × Equiv.Perm (Fin n) ×
        {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)} ×
        (Fin (primRootTrials n) → Fin (dyadicPrimeSubOneProd (aliasLp n))) × AliasCoins n) ×
      ChkCoins (dyadicPrimeSubOneProd (aliasLp n) * (12 * n ^ 2 + 1)) n =>
    let P := y.1.2.2.1
    let g := spSelectedPrimRoot P y.1.2.2.2.1
    let ω_Q := castChkCoins (mul_dvd_mul_right (sub_one_dvd_dyadicPrimeSubOneProd P.2) _) y.2
    let bMod : Fin n → ZMod (P.1 - 1) × ZMod (12 * n ^ 2 + 1) :=
      fun i => ((bsgsDlog P.1 g (inst.a i : ZMod P.1) : ZMod (P.1 - 1)),
        (valPos (y.1.1 i) : ZMod (12 * n ^ 2 + 1)))
    let ρMod : Fin (12 * n ^ 2 + 1) → ZMod (P.1 - 1) × ZMod (12 * n ^ 2 + 1) :=
      fun s => ((bsgsDlog P.1 g (inst.t : ZMod P.1) : ZMod (P.1 - 1)),
        (s.val : ZMod (12 * n ^ 2 + 1)))
    (checksumAlg (groupSplitZModProd (P.1 - 1) (12 * n ^ 2 + 1)) bMod ρMod ω_Q).1 = true ∨
    ∃ s : Fin (12 * n ^ 2 + 1), (1 / 4 : ℝ) ≤
      ‖(checksumAlg (groupSplitZModProd (P.1 - 1) (12 * n ^ 2 + 1)) bMod ρMod ω_Q).2 s -
        binChecksum bMod ω_Q.1 (ρMod s)‖) ≤ 1 / 32
  rw [unifProb_prod (fun (pre : (Fin n → Fin (12 * n)) × Equiv.Perm (Fin n) ×
        {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)} ×
        (Fin (primRootTrials n) → Fin (dyadicPrimeSubOneProd (aliasLp n))) × AliasCoins n)
      (ω_chk : ChkCoins (dyadicPrimeSubOneProd (aliasLp n) * (12 * n ^ 2 + 1)) n) =>
    let P := pre.2.2.1
    let g := spSelectedPrimRoot P pre.2.2.2.1
    let ω_Q := castChkCoins (mul_dvd_mul_right (sub_one_dvd_dyadicPrimeSubOneProd P.2) _) ω_chk
    let bMod : Fin n → ZMod (P.1 - 1) × ZMod (12 * n ^ 2 + 1) :=
      fun i => ((bsgsDlog P.1 g (inst.a i : ZMod P.1) : ZMod (P.1 - 1)),
        (valPos (pre.1 i) : ZMod (12 * n ^ 2 + 1)))
    let ρMod : Fin (12 * n ^ 2 + 1) → ZMod (P.1 - 1) × ZMod (12 * n ^ 2 + 1) :=
      fun s => ((bsgsDlog P.1 g (inst.t : ZMod P.1) : ZMod (P.1 - 1)),
        (s.val : ZMod (12 * n ^ 2 + 1)))
    (checksumAlg (groupSplitZModProd (P.1 - 1) (12 * n ^ 2 + 1)) bMod ρMod ω_Q).1 = true ∨
    ∃ s : Fin (12 * n ^ 2 + 1), (1 / 4 : ℝ) ≤
      ‖(checksumAlg (groupSplitZModProd (P.1 - 1) (12 * n ^ 2 + 1)) bMod ρMod ω_Q).2 s -
        binChecksum bMod ω_Q.1 (ρMod s)‖)]
  refine (unifAvg_le_of_pointwise fun ⟨u, σ_pre, P, gCoins, ω_al⟩ => ?_).trans (unifAvg_const _).le
  dsimp only
  rw [unifProb_castChkCoins (mul_dvd_mul_right (sub_one_dvd_dyadicPrimeSubOneProd P.2) _)
    (fun ω_Q : ChkCoins ((P.1 - 1) * (12 * n ^ 2 + 1)) n =>
      let g := spSelectedPrimRoot P gCoins
      let bMod : Fin n → ZMod (P.1 - 1) × ZMod (12 * n ^ 2 + 1) :=
        fun i => ((bsgsDlog P.1 g (inst.a i : ZMod P.1) : ZMod (P.1 - 1)),
          (valPos (u i) : ZMod (12 * n ^ 2 + 1)))
      let ρMod : Fin (12 * n ^ 2 + 1) → ZMod (P.1 - 1) × ZMod (12 * n ^ 2 + 1) :=
        fun s => ((bsgsDlog P.1 g (inst.t : ZMod P.1) : ZMod (P.1 - 1)),
          (s.val : ZMod (12 * n ^ 2 + 1)))
      (checksumAlg (groupSplitZModProd (P.1 - 1) (12 * n ^ 2 + 1)) bMod ρMod ω_Q).1 = true ∨
      ∃ s : Fin (12 * n ^ 2 + 1), (1 / 4 : ℝ) ≤
        ‖(checksumAlg (groupSplitZModProd (P.1 - 1) (12 * n ^ 2 + 1)) bMod ρMod ω_Q).2 s -
          binChecksum bMod ω_Q.1 (ρMod s)‖)]
  obtain ⟨hQ₀_le, hG_lb, hG_ub, hmaxS⟩ := sp_prime_size_bounds hn40 hn_Q₀ P
  exact hchk P (spSelectedPrimRoot P gCoins) u hQ₀_le hG_lb hG_ub hmaxS

/-- **Every-Input Worst-Case Correctness Probability for Exact Subset Product (`>= 5 / 6`,
ZERO Integer Factoring):**
For every `c : ℕ`, there exists `n₀` such that for all `n >= n₀`, `b <= n^c`, and EVERY worst-case
instance `inst : SubsetProductInstance n b` (BOTH YES-instances and NO-instances, arbitrary
`t : ℕ`, ZERO factoring of `a_i` or `t`), the exact fraction of coins `ω ∈ SubsetProductCoins n`
on which `subsetProductDecider c inst ω = SubsetProductHasSolution inst` is at least `5 / 6`. -/
theorem subsetProductDecider_correct_prob_ge (c : ℕ) :
    ∃ n₀ : ℕ, 500 ≤ n₀ ∧ ∀ {n b : ℕ}, n₀ ≤ n → b ≤ n ^ c →
      ∀ (inst : SubsetProductInstance n b),
        (5 : ℝ) / 6 ≤
          unifProb (fun ω : SubsetProductCoins n =>
            subsetProductDecider c inst ω = SubsetProductHasSolution inst) := by
  obtain ⟨n_gp, hn_gp40, hgp⟩ := spAlias_goodPrime_fail_prob_le c
  obtain ⟨n_comp, hn_comp20k, hcomp⟩ := spAlias_complete_fail_prob_le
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
  have hcompl := unifProb_compl (fun ω : SubsetProductCoins n =>
    subsetProductDecider c inst ω = SubsetProductHasSolution inst)
  suffices hfail : unifProb (fun ω : SubsetProductCoins n =>
      subsetProductDecider c inst ω ≠ SubsetProductHasSolution inst) ≤ 1 / 6 by linarith
  -- Case 0: Trivial NO-instance (`t = 0 ∨ prod_i a_i < t`) -> error probability = 0.
  by_cases htriv : inst.t = 0 ∨ ∏ i : Fin n, inst.a i < inst.t
  · have hno : SubsetProductHasSolution inst = false := by
      rw [SubsetProductHasSolution_def, decide_eq_false_iff_not]
      rintro ⟨I, hI⟩
      rcases htriv with ht0 | hgt
      · have hpos : 0 < ∏ i ∈ I, inst.a i := Finset.prod_pos fun i _ => inst.hapos i
        omega
      · have hle : ∏ i ∈ I, inst.a i ≤ ∏ i : Fin n, inst.a i :=
          Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ I)
            fun i _ _ => inst.hapos i
        omega
    have hzero : unifProb (fun ω : SubsetProductCoins n =>
        subsetProductDecider c inst ω ≠ SubsetProductHasSolution inst) = 0 := by
      refine (unifProb_congr fun ω => ?_).trans unifProb_false
      unfold subsetProductDecider
      simp [htriv, hno]
    rw [hzero]; norm_num
  have ht1 : 1 ≤ inst.t := by omega
  have ht : inst.t ≤ ∏ i : Fin n, inst.a i := by omega
  -- Split on Phase 2 multiplicative half-deficiency dichotomy.
  by_cases hlow : permMean (fun σ => multiplicativeDeficiency inst.a (permPrefix (n / 2) σ)) ≤
      (11175 / 1000000 : ℝ) * (n : ℝ)
  · -- Case 2 (Low Deficiency): compose all 6 bad events on `SubsetProductCoins n`.
    let BadIso (ω : SubsetProductCoins n) : Prop :=
      SubsetProductHasSolution inst = true ∧
      ¬ hasUniqueMin valPos
          (Finset.univ.filter fun x : Fin n → Bool =>
            ∏ i ∈ boolEquivFinset n x, inst.a i = inst.t) ω.1
    let BadGP (ω : SubsetProductCoins n) : Prop := ¬ spGoodPrime inst.a inst.t ω.2.2.1
    let BadPR (ω : SubsetProductCoins n) : Prop :=
      isPrimRoot ω.2.2.1.1 (spSelectedPrimRoot ω.2.2.1 ω.2.2.2.1) ≠ true
    let BadAW (ω : SubsetProductCoins n) : Prop :=
      aliasWorkCap c n < spOptRawWork inst.a inst.t ω.2.2.2.1 ω.2.2.1 ω.2.2.2.2.1
    let BadAM (ω : SubsetProductCoins n) : Prop :=
      spGoodPrime inst.a inst.t ω.2.2.1 ∧
      isPrimRoot ω.2.2.1.1 (spSelectedPrimRoot ω.2.2.1 ω.2.2.2.1) = true ∧
      ∃ s : Fin (12 * n ^ 2 + 1), ∃ I : Finset (Fin n),
        ∑ i ∈ I, (bsgsDlog ω.2.2.1.1 (spSelectedPrimRoot ω.2.2.1 ω.2.2.2.1)
            (inst.a i : ZMod ω.2.2.1.1) : ZMod (ω.2.2.1.1 - 1)) =
          (bsgsDlog ω.2.2.1.1 (spSelectedPrimRoot ω.2.2.1 ω.2.2.2.1)
            (inst.t : ZMod ω.2.2.1.1) : ZMod (ω.2.2.1.1 - 1)) ∧
        ∑ i ∈ I, valPos (ω.1 i) = s.val ∧
        ∏ i ∈ I, inst.a i ≠ inst.t ∧
        I ∉ spAliasRawOut inst.a inst.t ω.1 ω.2.2.1
          (spSelectedPrimRoot ω.2.2.1 ω.2.2.2.1) ω.2.2.2.2.1 s
    let BadChk (ω : SubsetProductCoins n) : Prop :=
      let P := ω.2.2.1
      let g := spSelectedPrimRoot P ω.2.2.2.1
      let ω_Q := castChkCoins (mul_dvd_mul_right (sub_one_dvd_dyadicPrimeSubOneProd P.2) _)
        ω.2.2.2.2.2
      let bMod : Fin n → ZMod (P.1 - 1) × ZMod (12 * n ^ 2 + 1) :=
        fun i => ((bsgsDlog P.1 g (inst.a i : ZMod P.1) : ZMod (P.1 - 1)),
          (valPos (ω.1 i) : ZMod (12 * n ^ 2 + 1)))
      let ρMod : Fin (12 * n ^ 2 + 1) → ZMod (P.1 - 1) × ZMod (12 * n ^ 2 + 1) :=
        fun s => ((bsgsDlog P.1 g (inst.t : ZMod P.1) : ZMod (P.1 - 1)),
          (s.val : ZMod (12 * n ^ 2 + 1)))
      (checksumAlg (groupSplitZModProd (P.1 - 1) (12 * n ^ 2 + 1)) bMod ρMod ω_Q).1 = true ∨
      ∃ s : Fin (12 * n ^ 2 + 1), (1 / 4 : ℝ) ≤
        ‖(checksumAlg (groupSplitZModProd (P.1 - 1) (12 * n ^ 2 + 1)) bMod ρMod ω_Q).2 s -
          binChecksum bMod ω_Q.1 (ρMod s)‖
    have hcover : ∀ ω : SubsetProductCoins n,
        subsetProductDecider c inst ω ≠ SubsetProductHasSolution inst →
        BadIso ω ∨ BadGP ω ∨ BadPR ω ∨ BadAW ω ∨ BadAM ω ∨ BadChk ω := fun ω hne => by
      by_contra hgood
      push Not at hgood
      rcases hgood with ⟨h1, h2, h3, h4, h5, h6⟩
      have hgp_true : spGoodPrime inst.a inst.t ω.2.2.1 := not_not.mp h2
      have hgp_true' := (spGoodPrime_iff inst.a inst.t ω.2.2.1).mp hgp_true
      have hpr_true : isPrimRoot ω.2.2.1.1 (spSelectedPrimRoot ω.2.2.1 ω.2.2.2.1) = true :=
        not_not.mp h3
      have hopt_eq : spPrimRootOpt inst.a inst.t ω.2.2.2.1 ω.2.2.1 =
          some (spSelectedPrimRoot ω.2.2.1 ω.2.2.2.1) := by
        unfold spPrimRootOpt; simp [hgp_true'.1, hgp_true'.2.1, hpr_true]
      have hAW_no : ¬ (spAliasAlg c inst.a inst.t ω.1 ω.2.2.1
          (spSelectedPrimRoot ω.2.2.1 ω.2.2.2.1) ω.2.2.2.2.1).1 = true := by
        rw [spAliasAlg_aborted_iff]
        dsimp only [BadAW] at h4
        unfold spOptRawWork at h4
        rw [hopt_eq] at h4
        exact h4
      have hAM_no : ¬ (∃ s : Fin (12 * n ^ 2 + 1), ∃ I : Finset (Fin n),
          ∑ i ∈ I, (bsgsDlog ω.2.2.1.1 (spSelectedPrimRoot ω.2.2.1 ω.2.2.2.1)
              (inst.a i : ZMod ω.2.2.1.1) : ZMod (ω.2.2.1.1 - 1)) =
            (bsgsDlog ω.2.2.1.1 (spSelectedPrimRoot ω.2.2.1 ω.2.2.2.1)
              (inst.t : ZMod ω.2.2.1.1) : ZMod (ω.2.2.1.1 - 1)) ∧
          ∑ i ∈ I, valPos (ω.1 i) = s.val ∧
          ∏ i ∈ I, inst.a i ≠ inst.t ∧
          I ∉ spAliasRawOut inst.a inst.t ω.1 ω.2.2.1
            (spSelectedPrimRoot ω.2.2.1 ω.2.2.2.1) ω.2.2.2.2.1 s) :=
        fun h => h5 ⟨hgp_true, hpr_true, h⟩
      exact hne (sp_good_coin_correct c inst ht1 ht ω h1 hgp_true hpr_true hAW_no hAM_no h6)
    have hP_iso : unifProb BadIso ≤ 1 / 12 := sp_badIso_prob_le (by omega) inst
    have hP_gp : unifProb BadGP ≤ 1 / 192 := by
      dsimp only [BadGP]
      rw [unifProb_prod_snd (Ω₁ := Fin n → Fin (12 * n)) (fun (r : Equiv.Perm (Fin n) ×
          {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)} ×
          (Fin (primRootTrials n) → Fin (dyadicPrimeSubOneProd (aliasLp n))) × AliasCoins n ×
          ChkCoins (dyadicPrimeSubOneProd (aliasLp n) * (12 * n ^ 2 + 1)) n) =>
        ¬ spGoodPrime inst.a inst.t r.2.1)]
      rw [unifProb_prod_snd (Ω₁ := Equiv.Perm (Fin n)) (fun (r :
          {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)} ×
          (Fin (primRootTrials n) → Fin (dyadicPrimeSubOneProd (aliasLp n))) × AliasCoins n ×
          ChkCoins (dyadicPrimeSubOneProd (aliasLp n) * (12 * n ^ 2 + 1)) n) =>
        ¬ spGoodPrime inst.a inst.t r.1)]
      rw [unifProb_prod_fst (Ω₁ := {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)})
        (fun P => ¬ spGoodPrime inst.a inst.t P)]
      exact hgp hn_gp hb inst.a inst.hapos inst.ha inst.t ht1 ht
    have hP_pr : unifProb BadPR ≤ 1 / 192 := sp_badPrimRoot_prob_le (by omega)
    have hP_aw : unifProb BadAW ≤ 1 / 48 :=
      sp_badAliasWork_prob_le c (by omega) hb inst ht
    have hP_am : unifProb BadAM ≤ 1 / 96 := by
      let eAl : SubsetProductCoins n ≃
          ((Fin n → Fin (12 * n)) × Equiv.Perm (Fin n) ×
            {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)} ×
            (Fin (primRootTrials n) → Fin (dyadicPrimeSubOneProd (aliasLp n))) ×
            ChkCoins (dyadicPrimeSubOneProd (aliasLp n) * (12 * n ^ 2 + 1)) n) ×
          AliasCoins n :=
        { toFun := fun ω => ((ω.1, ω.2.1, ω.2.2.1, ω.2.2.2.1, ω.2.2.2.2.2), ω.2.2.2.2.1)
          invFun := fun y => (y.1.1, y.1.2.1, y.1.2.2.1, y.1.2.2.2.1, y.2, y.1.2.2.2.2)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← unifProb_equiv eAl.symm]
      change unifProb (fun y : ((Fin n → Fin (12 * n)) × Equiv.Perm (Fin n) ×
            {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)} ×
            (Fin (primRootTrials n) → Fin (dyadicPrimeSubOneProd (aliasLp n))) ×
            ChkCoins (dyadicPrimeSubOneProd (aliasLp n) * (12 * n ^ 2 + 1)) n) ×
          AliasCoins n =>
        BadAM (y.1.1, y.1.2.1, y.1.2.2.1, y.1.2.2.2.1, y.2, y.1.2.2.2.2)) ≤ 1 / 96
      rw [unifProb_prod (fun (ctx : (Fin n → Fin (12 * n)) × Equiv.Perm (Fin n) ×
            {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)} ×
            (Fin (primRootTrials n) → Fin (dyadicPrimeSubOneProd (aliasLp n))) ×
            ChkCoins (dyadicPrimeSubOneProd (aliasLp n) * (12 * n ^ 2 + 1)) n)
          (ω_al : AliasCoins n) =>
        BadAM (ctx.1, ctx.2.1, ctx.2.2.1, ctx.2.2.2.1, ω_al, ctx.2.2.2.2))]
      refine (unifAvg_le_of_pointwise fun ⟨u, σ_pre, P, gCoins, ω_chk⟩ => ?_).trans
        (unifAvg_const _).le
      dsimp only [BadAM]
      by_cases hc : spGoodPrime inst.a inst.t P ∧
          isPrimRoot P.1 (spSelectedPrimRoot P gCoins) = true
      · refine (unifProb_mono fun _ h => h.2.2).trans ?_
        exact hcomp hn_comp inst.a inst.hapos inst.t u P (spSelectedPrimRoot P gCoins) hc.1 hc.2
          hlow
      · have hz : unifProb (fun ω_al : AliasCoins n =>
            spGoodPrime inst.a inst.t P ∧
            isPrimRoot P.1 (spSelectedPrimRoot P gCoins) = true ∧
            ∃ s : Fin (12 * n ^ 2 + 1), ∃ I : Finset (Fin n),
              ∑ i ∈ I, (bsgsDlog P.1 (spSelectedPrimRoot P gCoins)
                  (inst.a i : ZMod P.1) : ZMod (P.1 - 1)) =
                (bsgsDlog P.1 (spSelectedPrimRoot P gCoins)
                  (inst.t : ZMod P.1) : ZMod (P.1 - 1)) ∧
              ∑ i ∈ I, valPos (u i) = s.val ∧
              ∏ i ∈ I, inst.a i ≠ inst.t ∧
              I ∉ spAliasRawOut inst.a inst.t u P (spSelectedPrimRoot P gCoins) ω_al s) = 0 :=
          (unifProb_congr fun _ => ⟨fun h => absurd ⟨h.1, h.2.1⟩ hc, False.elim⟩).trans
            unifProb_false
        rw [hz]; norm_num
    have hP_chk : unifProb BadChk ≤ 1 / 32 :=
      sp_badChk_prob_le (by omega) hn_Q₀ inst (fun P g u hQ₀_le hG_lb hG_ub hmaxS =>
        hchk (groupSplitZModProd (P.1 - 1) (12 * n ^ 2 + 1))
          (fun i => ((bsgsDlog P.1 g (inst.a i : ZMod P.1) : ZMod (P.1 - 1)),
            (valPos (u i) : ZMod (12 * n ^ 2 + 1))))
          (fun s : Fin (12 * n ^ 2 + 1) =>
            ((bsgsDlog P.1 g (inst.t : ZMod P.1) : ZMod (P.1 - 1)),
              (s.val : ZMod (12 * n ^ 2 + 1))))
          hn_chk hQ₀_le le_rfl (by rw [groupSplitZModProd_splitPoly]) hG_lb hG_ub
            (by rw [groupSplitZModProd_maxS]; exact hmaxS))
    have hunion : unifProb (fun ω : SubsetProductCoins n =>
        BadIso ω ∨ BadGP ω ∨ BadPR ω ∨ BadAW ω ∨ BadAM ω ∨ BadChk ω) ≤
        unifProb BadIso + unifProb BadGP + unifProb BadPR + unifProb BadAW +
          unifProb BadAM + unifProb BadChk := by
      have h1 := unifProb_or_le BadIso (fun ω => BadGP ω ∨ BadPR ω ∨ BadAW ω ∨ BadAM ω ∨ BadChk ω)
      have h2 := unifProb_or_le BadGP (fun ω => BadPR ω ∨ BadAW ω ∨ BadAM ω ∨ BadChk ω)
      have h3 := unifProb_or_le BadPR (fun ω => BadAW ω ∨ BadAM ω ∨ BadChk ω)
      have h4 := unifProb_or_le BadAW (fun ω => BadAM ω ∨ BadChk ω)
      have h5 := unifProb_or_le BadAM BadChk
      linarith
    exact (unifProb_mono hcover).trans (hunion.trans (by linarith))
  · -- Case 1 (High Deficiency): Phase 2 `prelimSubsetProductDP` succeeds with prob >= 47/48.
    have himp : ∀ ω : SubsetProductCoins n,
        subsetProductDecider c inst ω ≠ SubsetProductHasSolution inst →
        prelimSubsetProductDP inst.a inst.t ω.2.1 = none := fun ω hne => by
      cases hpre : prelimSubsetProductDP inst.a inst.t ω.2.1 with
      | none => rfl
      | some ans =>
        exfalso
        have hdec : subsetProductDecider c inst ω = ans := by
          unfold subsetProductDecider
          simp [htriv, hpre]
        rw [SubsetProductHasSolution_def] at hne
        exact hne (hdec.trans (prelimSubsetProductDP_sound inst.a inst.t ω.2.1 hpre))
    refine (unifProb_mono himp).trans ?_
    rw [unifProb_prod_snd (Ω₁ := Fin n → Fin (12 * n)) (fun (r : Equiv.Perm (Fin n) ×
        {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)} ×
        (Fin (primRootTrials n) → Fin (dyadicPrimeSubOneProd (aliasLp n))) × AliasCoins n ×
        ChkCoins (dyadicPrimeSubOneProd (aliasLp n) * (12 * n ^ 2 + 1)) n) =>
      prelimSubsetProductDP inst.a inst.t r.1 = none)]
    rw [unifProb_prod_fst (Ω₁ := Equiv.Perm (Fin n))
      (fun σ => prelimSubsetProductDP inst.a inst.t σ = none)]
    exact (prelimSubsetProductDP_highDef_fail_le hn_big inst.a inst.t hlow).trans (by norm_num)

/-- **Combined End-to-End Worst-Case Exact Subset Product Theorem (`O*(2^{0.48885 n})`,
prob `>= 5 / 6`, ZERO Integer Factoring):**
Packages the deterministic every-execution work bound and every-input correctness probability
on the single finite joint product probability space `SubsetProductCoins n`, with zero factoring
of the inputs `a_i` or target `t`. -/
theorem endToEnd_worstCase_subsetProduct_048885_noFactoring (c : ℕ) :
    ∃ (n₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ {n b : ℕ}, n₀ ≤ n → b ≤ n ^ c →
      ∀ (inst : SubsetProductInstance n b),
        (∀ ω : SubsetProductCoins n,
          0 ≤ subsetProductWork c inst ω ∧
          subsetProductWork c inst ω ≤ C * (2 : ℝ) ^ ((48885 / 100000 : ℝ) * (n : ℝ))) ∧
        (5 : ℝ) / 6 ≤
          unifProb (fun ω : SubsetProductCoins n =>
            subsetProductDecider c inst ω = SubsetProductHasSolution inst) := by
  obtain ⟨C, hC, hwork⟩ := subsetProductDecider_worstCase_work c
  obtain ⟨n₀, hn₀, hcorr⟩ := subsetProductDecider_correct_prob_ge c
  exact ⟨n₀, C, hC, fun {n b} hn hb inst =>
    ⟨fun ω => ⟨subsetProductWork_nonneg c inst ω, hwork (le_trans hn₀ hn) inst ω⟩,
     hcorr hn hb inst⟩⟩

end Papers.subset_sum_product_0488
