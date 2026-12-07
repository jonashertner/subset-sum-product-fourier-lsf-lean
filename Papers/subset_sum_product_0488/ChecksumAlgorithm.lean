module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.ZMod.Basic
public import Papers.subset_sum_product_0488.BoxcarBlocks
public import Papers.subset_sum_product_0488.BoxcarFiniteCircle
public import Papers.subset_sum_product_0488.ChecksumEstimator
public import Papers.subset_sum_product_0488.ChecksumFilter
public import Papers.subset_sum_product_0488.ChecksumWork
public import Papers.subset_sum_product_0488.FiniteProbSpace

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Phase 5C: Joint Finite-Probability-Space MSE Composition & Main Phase 5 Theorem

Proves the end-to-end Phase 5 correctness theorem `checksumAlg_spec` on the single non-dependent
finite product probability space `ChkCoins Q n`, composing:
1. Work-budget Markov bound (`<= 1 / 96`, via `expected_chkRawWork_le`);
2. Global block-product coverage failure (`<= 1 / 192`, via `checksum_coverage_fail_prob_le`);
3. Per-pattern match-set size Markov truncation (`<= 1 / 192`, via `expected_chkMatchSet_coins_le`);
4. Two-regime greedy domination + Cert B finite-circle moment bounds + conditional/unconditional
   importance-sampling MSE (`<= 1 / 192`, via `conditional_mse_bound`,
   `checksum_unconditional_mse_bound`, and `pattern_sum_error_markov`).

Total Phase 5 failure probability across all `N_tgt <= 12 n^2 + 1` targets simultaneously is at
most `1/96 + 1/192 + 1/192 + 1/192 = 5/192 <= 1/32`.
-/

public section

namespace Papers.subset_sum_product_0488

open scoped BigOperators

section Correctness

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
variable {Q n : ℕ} [NeZero Q]

private local instance instNonemptyChkSamp2 (n : ℕ) :
    Nonempty (Fin (chkNumSamples n) → Fin (Nat.factorial (chkMaxMatchBound n))) :=
  ⟨fun _ => ⟨0, Nat.factorial_pos _⟩⟩

private noncomputable def chkPatLexp (n : ℕ) (π : ChkPat) : ℝ :=
  (8 * (n : ℝ)) ^ chkBBlk * (8 * (12 * (n : ℝ) ^ 2 + 1)) *
    (2 : ℝ) ^ ((certBEta + 4 * chkEps) * (n : ℝ) - ∑ r ∈ chkActiveBlocks n π, patU n π r)

private noncomputable def chkPatLcap (n : ℕ) (π : ChkPat) : ℝ :=
  192 * (Fintype.card ChkPat : ℝ) * chkPatLexp n π

private noncomputable def chkTruncErr (GS : GroupSplit G Q) (b : Fin n → G)
    (ρ_s : G) (ω : ChkCoins Q n) (π : ChkPat) : ℂ :=
  letI := Classical.propDecidable (((chkMatchSet GS b ω.1 ω.2.1 π).card : ℝ) ≤ chkPatLcap n π)
  if ((chkMatchSet GS b ω.1 ω.2.1 π).card : ℝ) ≤ chkPatLcap n π then
    let covered := Finset.univ.filter (fun k : G => 0 < chkMu GS b ω.1 ω.2.1 π k)
    chkPatternEst GS b ρ_s π ω -
      (∑ k ∈ covered, chkPatIntegrand GS b ω.1 ρ_s π k) / (Fintype.card G : ℂ)
  else 0

private lemma chkBadL_prob_le (GS : GroupSplit G Q) (b : Fin n → G)
    (hn1 : 1 ≤ n) (hS : ∀ π : ChkPat, chkSplitS n π ≤ GS.maxS)
    (hG_ub : (Fintype.card G : ℝ) ≤ 4 * (12 * (n : ℝ) ^ 2 + 1) *
      (2 : ℝ) ^ (certBEta * (n : ℝ))) :
    unifProb (fun ω : ChkCoins Q n =>
        ∃ π : ChkPat, chkPatLcap n π < ((chkMatchSet GS b ω.1 ω.2.1 π).card : ℝ)) ≤
      1 / 192 := by
  refine (unifProb_exists_le _).trans ?_
  have hπL : ∀ π : ChkPat,
      unifProb (fun ω : ChkCoins Q n =>
        chkPatLcap n π < ((chkMatchSet GS b ω.1 ω.2.1 π).card : ℝ)) ≤
      1 / (192 * (Fintype.card ChkPat : ℝ)) := fun π => by
    have hLexp_pos : 0 < chkPatLexp n π := by
      unfold chkPatLexp
      have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      positivity
    have hLcap_pos : 0 < chkPatLcap n π := by
      unfold chkPatLcap
      have : (0 : ℝ) < (Fintype.card ChkPat : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      positivity
    refine (unifProb_mono fun ω hω => le_of_lt hω).trans
      ((unifProb_markov (fun _ => Nat.cast_nonneg _) hLcap_pos).trans ?_)
    have hEmatch := expected_chkMatchSet_coins_le GS b π hn1 (hS π) hG_ub
    unfold chkPatLcap
    calc
      unifAvg (fun ω : ChkCoins Q n => ((chkMatchSet GS b ω.1 ω.2.1 π).card : ℝ)) /
          (192 * (Fintype.card ChkPat : ℝ) * chkPatLexp n π)
          ≤ chkPatLexp n π / (192 * (Fintype.card ChkPat : ℝ) * chkPatLexp n π) :=
            div_le_div_of_nonneg_right hEmatch hLcap_pos.le
      _ = 1 / (192 * (Fintype.card ChkPat : ℝ)) := by
            have hpat : (Fintype.card ChkPat : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
            field_simp [hLexp_pos.ne', hpat]
  calc
    ∑ π : ChkPat, _ ≤ ∑ _π : ChkPat, (1 / (192 * (Fintype.card ChkPat : ℝ))) :=
      Finset.sum_le_sum fun π _ => hπL π
    _ = 1 / 192 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hpat : (Fintype.card ChkPat : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
      field_simp [hpat]

private lemma chkTruncErr_samp_avg_le (GS : GroupSplit G Q) (b : Fin n → G) (ρ_s : G)
    (π : ChkPat) (hex : ¬ chkIsExact n π)
    (hS : chkSplitS n π ≤ GS.maxS) (hG_pos : 0 < Fintype.card G)
    (hG_match_ub : (Fintype.card G : ℝ) ≤ (2 : ℝ) ^ (n + 8) * (12 * (n : ℝ) ^ 2 + 1))
    (p : (Fin n → ZMod Q) × (Fin (chkMaxBlockShifts n) → Fin n → ZMod Q)) :
    unifAvg (fun samp : Fin (chkNumSamples n) → Fin (Nat.factorial (chkMaxMatchBound n)) =>
      ‖chkTruncErr GS b ρ_s (p.1, p.2, samp) π‖ ^ 2) ≤
    (1 / ((Fintype.card G : ℝ) ^ 2)) *
      ∑ k : G, (chkPatLcap n π / (chkNumSamples n : ℝ)) *
        (letI := Classical.propDecidable (patternOf (shiftedAngle GS.FG b p.1 k) = π)
         if patternOf (shiftedAngle GS.FG b p.1 k) = π then
           ‖fourierIntegrand GS.FG b p.1 ρ_s k‖ ^ 2 else 0) := by
  set M := chkMatchSet GS b p.1 p.2 π
  have hLcap_nn : 0 ≤ chkPatLcap n π := by unfold chkPatLcap chkPatLexp; positivity
  by_cases hLπ : (M.card : ℝ) ≤ chkPatLcap n π
  · by_cases hpos : 0 < M.card
    · have hM_le_max : M.card ≤ chkMaxMatchBound n :=
        chkMatchSet_card_le_bound GS b p.1 p.2 π hS hG_match_ub
      have hdvd : M.card ∣ Nat.factorial (chkMaxMatchBound n) :=
        Nat.dvd_factorial hpos hM_le_max
      let eM : Fin M.card ≃ {m // m ∈ M} :=
        (Fintype.equivFinOfCardEq (Fintype.card_coe M)).symm
      let J := chkPatIntegrand GS b p.1 ρ_s π
      let mu := chkMu GS b p.1 p.2 π
      have hmu_eq : mu = fun k => (M.filter (fun m => chkComb GS π m = k)).card :=
        funext fun k => chkMu_def GS b p.1 p.2 π k
      let covered := Finset.univ.filter (fun k : G => 0 < mu k)
      let V_cov : ℂ := (∑ k ∈ covered, J k) / (Fintype.card G : ℂ)
      let gSamp : (Fin (chkNumSamples n) → Fin M.card) → ℝ := fun y =>
        ‖(∑ j : Fin (chkNumSamples n),
          invMultSample (chkComb GS π) J mu M.card (eM (y j)).1) /
            (chkNumSamples n : ℂ) - V_cov‖ ^ 2
      have hLπ' : ((chkMatchSet GS b p.1 p.2 π).card : ℝ) ≤ chkPatLcap n π := hLπ
      have hpos' : 0 < (chkMatchSet GS b p.1 p.2 π).card := hpos
      have hrew : (fun samp : Fin (chkNumSamples n) →
          Fin (Nat.factorial (chkMaxMatchBound n)) =>
          ‖chkTruncErr GS b ρ_s (p.1, p.2, samp) π‖ ^ 2) =
          fun samp => gSamp (fun j => ⟨(samp j).val % M.card, Nat.mod_lt _ hpos⟩) := by
        funext samp
        unfold chkTruncErr
        simp only [hLπ', ↓reduceIte]
        rw [chkPatternEst_def]
        simp only [hpos', hex, ↓reduceDIte, ↓reduceIte]
        rfl
      rw [hrew, unifAvg_pi_fin_mod_dvd hpos (Nat.factorial_pos _) hdvd gSamp]
      rw [← unifAvg_equiv (Equiv.piCongrRight (fun _ : Fin (chkNumSamples n) => eM.symm))]
      have heq_f : (fun (y : Fin (chkNumSamples n) → {m // m ∈ M}) =>
          gSamp (Equiv.piCongrRight (fun _ : Fin (chkNumSamples n) => eM.symm) y)) =
          fun y => ‖(∑ j : Fin (chkNumSamples n),
            invMultSample (chkComb GS π) J mu M.card (y j).1) /
              (chkNumSamples n : ℂ) - V_cov‖ ^ 2 := by
        funext y; dsimp only [gSamp]; simp
      rw [heq_f]
      have hunif_eq : unifAvg (fun y : Fin (chkNumSamples n) → {m // m ∈ M} =>
          ‖(∑ j : Fin (chkNumSamples n),
            invMultSample (chkComb GS π) J mu M.card (y j).1) /
              (chkNumSamples n : ℂ) - V_cov‖ ^ 2) =
          (∑ y : Fin (chkNumSamples n) → {m // m ∈ M},
            ‖(∑ j : Fin (chkNumSamples n),
              invMultSample (chkComb GS π) J mu M.card (y j).1) /
                (chkNumSamples n : ℂ) - V_cov‖ ^ 2) /
            ((M.card : ℝ) ^ chkNumSamples n) := by
        rw [unifAvg_def, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, Nat.cast_pow]
      rw [hunif_eq]
      have hcond := conditional_mse_bound M (chkComb GS π) J (chkNumSamples n)
        (chkNumSamples_pos n) hpos hG_pos
      have hcond' : (∑ y : Fin (chkNumSamples n) → {m // m ∈ M},
          ‖(∑ j : Fin (chkNumSamples n),
            invMultSample (chkComb GS π) J mu M.card (y j).1) /
              (chkNumSamples n : ℂ) - V_cov‖ ^ 2) /
          ((M.card : ℝ) ^ chkNumSamples n) ≤
          (1 / ((chkNumSamples n : ℝ) * (Fintype.card G : ℝ) ^ 2)) *
            ∑ k ∈ covered, ((M.card : ℝ) / (mu k : ℝ)) * ‖J k‖ ^ 2 := by
        dsimp only [V_cov, covered]; rw [hmu_eq]; exact hcond
      refine hcond'.trans ?_
      have hNs_pos : (0 : ℝ) < (chkNumSamples n : ℝ) :=
        Nat.cast_pos.mpr (chkNumSamples_pos n)
      have h1 : (1 / ((chkNumSamples n : ℝ) * (Fintype.card G : ℝ) ^ 2)) *
          ∑ k ∈ covered, ((M.card : ℝ) / (mu k : ℝ)) * ‖J k‖ ^ 2 =
          (1 / ((Fintype.card G : ℝ) ^ 2)) *
          ∑ k ∈ covered, ((M.card : ℝ) / ((chkNumSamples n : ℝ) * (mu k : ℝ))) * ‖J k‖ ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [h1]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc
        ∑ k ∈ covered, ((M.card : ℝ) / ((chkNumSamples n : ℝ) * (mu k : ℝ))) * ‖J k‖ ^ 2
            ≤ ∑ k ∈ covered, (chkPatLcap n π / (chkNumSamples n : ℝ)) * ‖J k‖ ^ 2 := by
              refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
              have hmu1 : (1 : ℝ) ≤ (mu k : ℝ) := by
                exact_mod_cast (Finset.mem_filter.mp hk).2
              calc
                (M.card : ℝ) / ((chkNumSamples n : ℝ) * (mu k : ℝ))
                    ≤ chkPatLcap n π / ((chkNumSamples n : ℝ) * 1) :=
                      div_le_div₀ hLcap_nn hLπ (by positivity) (by nlinarith)
                _ = chkPatLcap n π / (chkNumSamples n : ℝ) := by ring
        _ ≤ ∑ k : G, (chkPatLcap n π / (chkNumSamples n : ℝ)) * ‖J k‖ ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
        _ = _ := by
              refine Finset.sum_congr rfl fun k _ => ?_
              dsimp only [J]; rw [chkPatIntegrand_def]; split_ifs <;> simp
    · have hLπ' : ((chkMatchSet GS b p.1 p.2 π).card : ℝ) ≤ chkPatLcap n π := hLπ
      have hpos' : ¬ 0 < (chkMatchSet GS b p.1 p.2 π).card := hpos
      have hz : ∀ samp, ‖chkTruncErr GS b ρ_s (p.1, p.2, samp) π‖ ^ 2 = 0 := fun samp => by
        unfold chkTruncErr
        simp only [hLπ', ↓reduceIte]
        rw [chkPatternEst_def]
        simp only [hpos', ↓reduceDIte]
        have hcov0 : Finset.univ.filter (fun k : G => 0 < chkMu GS b p.1 p.2 π k) = ∅ := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_lt, Nat.le_zero]
          have hle : chkMu GS b p.1 p.2 π k ≤ M.card := by
            rw [chkMu_def]; exact Finset.card_filter_le _ _
          omega
        rw [hcov0, Finset.sum_empty, zero_div, sub_self, norm_zero, zero_pow (by norm_num)]
      simp_rw [hz, unifAvg_const]
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => ?_)
      refine mul_nonneg (div_nonneg hLcap_nn (Nat.cast_nonneg _)) (by split_ifs <;> positivity)
  · have hLπ' : ¬ ((chkMatchSet GS b p.1 p.2 π).card : ℝ) ≤ chkPatLcap n π := hLπ
    have hz : ∀ samp, ‖chkTruncErr GS b ρ_s (p.1, p.2, samp) π‖ ^ 2 = 0 := fun samp => by
      unfold chkTruncErr; simp [hLπ']
    simp_rw [hz, unifAvg_const]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => ?_)
    refine mul_nonneg (div_nonneg hLcap_nn (Nat.cast_nonneg _)) (by split_ifs <;> positivity)

private lemma chkPattern_UV_approx (GS : GroupSplit G Q) (b : Fin n → G) (π : ChkPat)
    (hn_blk : chkBBlk ≤ n) (φ : Fin n → ZMod Q) (k : G)
    (hpk : patternOf (shiftedAngle GS.FG b φ k) = π) :
    |(∑ r : Fin chkBBlk, patU n π r) -
      ∑ i : Fin n, finU Q (shiftedAngle GS.FG b φ k i)| ≤ 3 * chkEps * (n : ℝ) ∧
    |(∑ r : Fin chkBBlk, patV n π r) -
      ∑ i : Fin n, finV Q (shiftedAngle GS.FG b φ k i)| ≤ 2 * chkEps * (n : ℝ) := by
  have hpart : ∀ (f : Fin n → ℝ),
      ∑ i : Fin n, f i = ∑ r : Fin chkBBlk, ∑ i ∈ chkBlk n r, f i := fun f => by
    rw [← Finset.sum_biUnion (chkBlk_disjoint n), chkBlk_biUnion]
  constructor
  · rw [hpart, ← Finset.sum_sub_distrib]
    calc
      |∑ r : Fin chkBBlk, (patU n π r - ∑ i ∈ chkBlk n r, finU Q _)|
          ≤ ∑ r : Fin chkBBlk, |patU n π r - ∑ i ∈ chkBlk n r, finU Q _| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r : Fin chkBBlk, 3 * chkEps * ((chkBlk n r).card : ℝ) :=
            Finset.sum_le_sum fun r _ => (patternOf_approx hn_blk _ hpk r).2.2.2.2.2.2.1
      _ = 3 * chkEps * (n : ℝ) := by
            rw [← Finset.mul_sum]; congr 1; exact_mod_cast chkBlk_sum_card n
  · rw [hpart, ← Finset.sum_sub_distrib]
    calc
      |∑ r : Fin chkBBlk, (patV n π r - ∑ i ∈ chkBlk n r, finV Q _)|
          ≤ ∑ r : Fin chkBBlk, |patV n π r - ∑ i ∈ chkBlk n r, finV Q _| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r : Fin chkBBlk, 2 * chkEps * ((chkBlk n r).card : ℝ) :=
            Finset.sum_le_sum fun r _ => (patternOf_approx hn_blk _ hpk r).2.2.2.2.2.2.2
      _ = 2 * chkEps * (n : ℝ) := by
            rw [← Finset.mul_sum]; congr 1; exact_mod_cast chkBlk_sum_card n

private lemma chkTruncErr_regime1_le (GS : GroupSplit G Q) (b : Fin n → G) (ρ_s : G)
    (π : ChkPat) (hn_blk : chkBBlk ≤ n)
    (hG_lb : (2 : ℝ) ^ (certBEta * (n : ℝ)) ≤ (Fintype.card G : ℝ))
    (hU_lt : ∑ r ∈ chkActiveBlocks n π, patU n π r <
      certBDelta * (n : ℝ) - 100 * ((n / chkBBlk + 1 : ℕ) : ℝ))
    (hcase1 : ∑ r : Fin chkBBlk, patU n π r ≤ ∑ r ∈ chkActiveBlocks n π, patU n π r)
    (hLN_le : chkPatLcap n π / (chkNumSamples n : ℝ) ≤
      (192 * (Fintype.card ChkPat : ℝ) * 13 * 8 * 8 ^ chkBBlk * (n : ℝ) ^ (chkBBlk + 2)) *
        (2 : ℝ) ^ (certBDelta * (n : ℝ) - ∑ r ∈ chkActiveBlocks n π, patU n π r +
          4 * chkEps * (n : ℝ)))
    (hQ1 : (∑ x : ZMod Q, boxcarM2 (angQ Q x) *
      (2 : ℝ) ^ ((834 / 100 : ℝ) * (2876 / 100000 - finU Q x))) / (Q : ℝ) <
      (2 : ℝ) ^ (51753 / 100000 : ℝ)) :
    unifExp (fun φ : Fin n → ZMod Q =>
      (1 / ((Fintype.card G : ℝ) ^ 2)) *
        ∑ k : G, (chkPatLcap n π / (chkNumSamples n : ℝ)) *
          (letI := Classical.propDecidable (patternOf (shiftedAngle GS.FG b φ k) = π)
           if patternOf (shiftedAngle GS.FG b φ k) = π then
             ‖fourierIntegrand GS.FG b φ ρ_s k‖ ^ 2 else 0)) ≤
      192 * (Fintype.card ChkPat : ℝ) * 13 * 8 * 8 ^ chkBBlk *
        (2 : ℝ) ^ (100 : ℝ) * (n : ℝ) ^ (chkBBlk + 2) *
        (2 : ℝ) ^ (-(5 / 100000 : ℝ) * (n : ℝ)) := by
  set R := chkActiveBlocks n π
  set C_pre : ℝ := 192 * (Fintype.card ChkPat : ℝ) * 13 * 8 * 8 ^ chkBBlk * (n : ℝ) ^ (chkBBlk + 2)
  let w1 : ZMod Q → ℝ := fun x => certBC1 * (certBDelta - finU Q x)
  have hmom1_nn : 0 ≤ finCircleMoment Q w1 := by
    rw [finCircleMoment_def]
    refine div_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg ?_
      (Real.rpow_pos_of_pos (by norm_num) _).le) (Nat.cast_nonneg _)
    linarith [Real.neg_one_le_cos (2 * Real.pi * (x.val : ℝ) / (Q : ℝ))]
  have hmom1 : finCircleMoment Q w1 ≤ (2 : ℝ) ^ certBMomUb := by
    rw [finCircleMoment_def, certBMomUb_eq]
    refine le_trans (le_of_eq ?_) hQ1.le
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [w1, boxcarM2, angQ]; rw [certBC1_eq, certBDelta_eq]
  set C_cap1 : ℝ := C_pre * (2 : ℝ) ^ ((4 + 3 * certBC1) * chkEps * (n : ℝ))
  have hdom1 : ∀ φ k,
      (chkPatLcap n π / (chkNumSamples n : ℝ)) *
        (letI := Classical.propDecidable (patternOf (shiftedAngle GS.FG b φ k) = π)
         if patternOf (shiftedAngle GS.FG b φ k) = π then
           ‖fourierIntegrand GS.FG b φ ρ_s k‖ ^ 2 else 0) ≤
      C_cap1 * (‖fourierIntegrand GS.FG b φ ρ_s k‖ ^ 2 *
        ∏ i : Fin n, (2 : ℝ) ^ (w1 (shiftedAngle GS.FG b φ k i))) := fun φ k => by
    by_cases hpk : patternOf (shiftedAngle GS.FG b φ k) = π
    · simp only [hpk, ↓reduceIte]
      have hU_err := (abs_le.mp (chkPattern_UV_approx GS b π hn_blk φ k hpk).1).1
      have hgap_nn : 0 ≤ certBDelta * (n : ℝ) - ∑ r ∈ R, patU n π r := by linarith
      have hsum_w : ∑ i : Fin n, w1 (shiftedAngle GS.FG b φ k i) =
          certBC1 * (certBDelta * (n : ℝ) -
            ∑ i : Fin n, finU Q (shiftedAngle GS.FG b φ k i)) := by
        dsimp only [w1]
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm (n : ℝ)]
      have hc1_ge : (1 : ℝ) ≤ certBC1 := by rw [certBC1_eq]; norm_num
      have hstep1 : certBDelta * (n : ℝ) - ∑ r ∈ R, patU n π r ≤
          certBC1 * (certBDelta * (n : ℝ) - ∑ r : Fin chkBBlk, patU n π r) := by
        have ha : certBDelta * (n : ℝ) - ∑ r ∈ R, patU n π r ≤
            certBDelta * (n : ℝ) - ∑ r : Fin chkBBlk, patU n π r := by linarith
        nlinarith
      have hstep2 : certBC1 * (certBDelta * (n : ℝ) - ∑ r : Fin chkBBlk, patU n π r) ≤
          certBC1 * (certBDelta * (n : ℝ) -
            ∑ i : Fin n, finU Q (shiftedAngle GS.FG b φ k i)) +
            3 * certBC1 * chkEps * (n : ℝ) := by
        have hc1_nn : 0 ≤ certBC1 := by linarith
        nlinarith
      have hexp_le : certBDelta * (n : ℝ) - ∑ r ∈ R, patU n π r + 4 * chkEps * (n : ℝ) ≤
          (4 + 3 * certBC1) * chkEps * (n : ℝ) +
            ∑ i : Fin n, w1 (shiftedAngle GS.FG b φ k i) := by rw [hsum_w]; linarith
      have hpow_le : (2 : ℝ) ^ (certBDelta * (n : ℝ) - ∑ r ∈ R, patU n π r +
          4 * chkEps * (n : ℝ)) ≤
          (2 : ℝ) ^ ((4 + 3 * certBC1) * chkEps * (n : ℝ)) *
            ∏ i : Fin n, (2 : ℝ) ^ (w1 (shiftedAngle GS.FG b φ k i)) := by
        rw [← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
      refine (mul_le_mul_of_nonneg_right hLN_le (sq_nonneg _)).trans ?_
      dsimp only [C_cap1]
      calc
        C_pre * (2 : ℝ) ^ (certBDelta * (n : ℝ) - ∑ r ∈ R, patU n π r +
            4 * chkEps * (n : ℝ)) * ‖fourierIntegrand GS.FG b φ ρ_s k‖ ^ 2
            ≤ C_pre * ((2 : ℝ) ^ ((4 + 3 * certBC1) * chkEps * (n : ℝ)) *
                ∏ i : Fin n, (2 : ℝ) ^ (w1 (shiftedAngle GS.FG b φ k i))) *
              ‖fourierIntegrand GS.FG b φ ρ_s k‖ ^ 2 := by gcongr
        _ = _ := by ring
    · simp only [hpk, ↓reduceIte, mul_zero]
      exact mul_nonneg (by dsimp only [C_cap1, C_pre]; positivity)
        (mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ =>
          (Real.rpow_pos_of_pos (by norm_num) _).le))
  have hmse1 := checksum_unconditional_mse_bound GS.FG b ρ_s w1
    (by dsimp only [C_cap1, C_pre]; positivity) hmom1_nn hmom1 hG_lb _ hdom1
  refine hmse1.trans ?_
  dsimp only [C_cap1, C_pre]
  rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  have h2pow : (2 : ℝ) ^ ((4 + 3 * certBC1) * chkEps * (n : ℝ) +
      (-certBEta + certBMomUb) * (n : ℝ)) ≤
      (2 : ℝ) ^ (100 : ℝ) * (2 : ℝ) ^ (-(5 / 100000 : ℝ) * (n : ℝ)) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    rw [certBC1_eq, chkEps_eq, certBEta_eq, certBMomUb_eq]
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  calc
    192 * (Fintype.card ChkPat : ℝ) * 13 * 8 * 8 ^ chkBBlk * (n : ℝ) ^ (chkBBlk + 2) *
      (2 : ℝ) ^ ((4 + 3 * certBC1) * chkEps * (n : ℝ) + (-certBEta + certBMomUb) * (n : ℝ))
        ≤ 192 * (Fintype.card ChkPat : ℝ) * 13 * 8 * 8 ^ chkBBlk * (n : ℝ) ^ (chkBBlk + 2) *
          ((2 : ℝ) ^ (100 : ℝ) * (2 : ℝ) ^ (-(5 / 100000 : ℝ) * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left h2pow (by positivity)
    _ = _ := by ring

private lemma chkTruncErr_regime2_le (GS : GroupSplit G Q) (b : Fin n → G) (ρ_s : G)
    (π : ChkPat) (hn_blk : chkBBlk ≤ n) (hn1 : 1 ≤ n)
    (hG_lb : (2 : ℝ) ^ (certBEta * (n : ℝ)) ≤ (Fintype.card G : ℝ))
    (hU_lt : ∑ r ∈ chkActiveBlocks n π, patU n π r <
      certBDelta * (n : ℝ) - 100 * ((n / chkBBlk + 1 : ℕ) : ℝ))
    (rStar : Fin chkBBlk)
    (hVsel_gt : certBVcap * (n : ℝ) < ∑ r : Fin chkBBlk, patV n π r)
    (hratio : ∑ r : Fin chkBBlk, patU n π r ≤
      ((∑ r ∈ chkActiveBlocks n π, patU n π r) + patU n π rStar) /
        (certBVcap * (n : ℝ)) * ∑ r : Fin chkBBlk, patV n π r)
    (hLN_le : chkPatLcap n π / (chkNumSamples n : ℝ) ≤
      (192 * (Fintype.card ChkPat : ℝ) * 13 * 8 * 8 ^ chkBBlk * (n : ℝ) ^ (chkBBlk + 2)) *
        (2 : ℝ) ^ (certBDelta * (n : ℝ) - ∑ r ∈ chkActiveBlocks n π, patU n π r +
          4 * chkEps * (n : ℝ)))
    (hQ2 : (∑ x : ZMod Q, boxcarM2 (angQ Q x) *
      (2 : ℝ) ^ ((814 / 100 : ℝ) * ((2876 / 46007 : ℝ) * finV Q x - finU Q x))) / (Q : ℝ) <
      (2 : ℝ) ^ (51753 / 100000 : ℝ)) :
    unifExp (fun φ : Fin n → ZMod Q =>
      (1 / ((Fintype.card G : ℝ) ^ 2)) *
        ∑ k : G, (chkPatLcap n π / (chkNumSamples n : ℝ)) *
          (letI := Classical.propDecidable (patternOf (shiftedAngle GS.FG b φ k) = π)
           if patternOf (shiftedAngle GS.FG b φ k) = π then
             ‖fourierIntegrand GS.FG b φ ρ_s k‖ ^ 2 else 0)) ≤
      192 * (Fintype.card ChkPat : ℝ) * 13 * 8 * 8 ^ chkBBlk *
        (2 : ℝ) ^ (100 : ℝ) * (n : ℝ) ^ (chkBBlk + 2) *
        (2 : ℝ) ^ (-(5 / 100000 : ℝ) * (n : ℝ)) := by
  set R := chkActiveBlocks n π
  set C_pre : ℝ := 192 * (Fintype.card ChkPat : ℝ) * 13 * 8 * 8 ^ chkBBlk * (n : ℝ) ^ (chkBBlk + 2)
  have hBv : 0 < certBVcap * (n : ℝ) := by
    rw [certBVcap_eq]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    positivity
  let w2 : ZMod Q → ℝ := fun x => certBC2 * (certBA * finV Q x - finU Q x)
  have hmom2_nn : 0 ≤ finCircleMoment Q w2 := by
    rw [finCircleMoment_def]
    refine div_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg ?_
      (Real.rpow_pos_of_pos (by norm_num) _).le) (Nat.cast_nonneg _)
    linarith [Real.neg_one_le_cos (2 * Real.pi * (x.val : ℝ) / (Q : ℝ))]
  have hmom2 : finCircleMoment Q w2 ≤ (2 : ℝ) ^ certBMomUb := by
    rw [finCircleMoment_def, certBMomUb_eq]
    refine le_trans (le_of_eq ?_) hQ2.le
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [w2, boxcarM2, angQ]; rw [certBC2_eq, certBA_eq]
  have hdiv : ((n / chkBBlk : ℕ) : ℝ) ≤ (n : ℝ) / (chkBBlk : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr chkBBlk_pos)]
    exact_mod_cast (show (n / chkBBlk) * chkBBlk ≤ n by
      rw [mul_comm]; exact Nat.mul_div_le n chkBBlk)
  have huStar_le : patU n π rStar ≤ 100 * ((n / chkBBlk + 1 : ℕ) : ℝ) := by
    have h1 := patU_le n π rStar
    have h2 : ((chkBlk n rStar).card : ℝ) ≤ ((n / chkBBlk + 1 : ℕ) : ℝ) := by
      exact_mod_cast chkBlk_card_le n rStar
    linarith
  have huStar_lin : patU n π rStar ≤ 100 * (n : ℝ) / (chkBBlk : ℝ) + 100 := by
    push_cast at huStar_le
    have hmul : 100 * ((n : ℝ) / (chkBBlk : ℝ)) = 100 * (n : ℝ) / (chkBBlk : ℝ) := by ring
    linarith
  have hUsel_le : (∑ r ∈ R, patU n π r) + patU n π rStar ≤ certBDelta * (n : ℝ) := by
    linarith [hU_lt, huStar_le]
  set U_sel := (∑ r ∈ R, patU n π r) + patU n π rStar
  set U_tot := ∑ r : Fin chkBBlk, patU n π r
  set V_tot := ∑ r : Fin chkBBlk, patV n π r
  have ha_eq : certBA * (certBVcap * (n : ℝ)) = certBDelta * (n : ℝ) := by
    rw [certBA_eq, certBVcap_eq, certBDelta_eq]; ring
  have hdiff_ge : certBDelta * (n : ℝ) - U_sel ≤ certBA * V_tot - U_tot := by
    have hratio_ge : 1 ≤ V_tot / (certBVcap * (n : ℝ)) := (one_le_div hBv).mpr hVsel_gt.le
    have h1 : certBA * V_tot - (U_sel / (certBVcap * (n : ℝ))) * V_tot =
        (certBDelta * (n : ℝ) - U_sel) * (V_tot / (certBVcap * (n : ℝ))) := by
      have : certBA = (certBDelta * (n : ℝ)) / (certBVcap * (n : ℝ)) := by
        rw [eq_div_iff hBv.ne']; exact ha_eq
      rw [this]; ring
    have h2 : certBDelta * (n : ℝ) - U_sel ≤
        (certBDelta * (n : ℝ) - U_sel) * (V_tot / (certBVcap * (n : ℝ))) :=
      le_mul_of_one_le_right (by linarith) hratio_ge
    linarith [hratio]
  have hc2_ge : (1 : ℝ) ≤ certBC2 := by rw [certBC2_eq]; norm_num
  have ha_nn : 0 ≤ certBA := by rw [certBA_eq]; norm_num
  have hc2_nn : 0 ≤ certBC2 := by linarith
  have hgap_nn : 0 ≤ certBA * V_tot - U_tot := by linarith [hUsel_le, hdiff_ge]
  have hstep1 : certBDelta * (n : ℝ) - ∑ r ∈ R, patU n π r ≤
      (certBA * V_tot - U_tot) + (100 * (n : ℝ) / (chkBBlk : ℝ) + 100) := by
    dsimp only [U_sel] at hdiff_ge; linarith
  have hstep2 : certBA * V_tot - U_tot ≤ certBC2 * (certBA * V_tot - U_tot) :=
    le_mul_of_one_le_left hgap_nn hc2_ge
  set C_cap2 : ℝ := C_pre * (2 : ℝ) ^ (100 +
    (4 * chkEps + 100 / (chkBBlk : ℝ) + certBC2 * (2 * certBA + 3) * chkEps) * (n : ℝ))
  have hdom2 : ∀ φ k,
      (chkPatLcap n π / (chkNumSamples n : ℝ)) *
        (letI := Classical.propDecidable (patternOf (shiftedAngle GS.FG b φ k) = π)
         if patternOf (shiftedAngle GS.FG b φ k) = π then
           ‖fourierIntegrand GS.FG b φ ρ_s k‖ ^ 2 else 0) ≤
      C_cap2 * (‖fourierIntegrand GS.FG b φ ρ_s k‖ ^ 2 *
        ∏ i : Fin n, (2 : ℝ) ^ (w2 (shiftedAngle GS.FG b φ k i))) := fun φ k => by
    by_cases hpk : patternOf (shiftedAngle GS.FG b φ k) = π
    · simp only [hpk, ↓reduceIte]
      have hUV := chkPattern_UV_approx GS b π hn_blk φ k hpk
      have hU_err := (abs_le.mp hUV.1).1
      have hV_err := (abs_le.mp hUV.2).2
      have hsum_w : ∑ i : Fin n, w2 (shiftedAngle GS.FG b φ k i) =
          certBC2 * (certBA * (∑ i : Fin n, finV Q (shiftedAngle GS.FG b φ k i)) -
            ∑ i : Fin n, finU Q (shiftedAngle GS.FG b φ k i)) := by
        dsimp only [w2]
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hV_mul : certBA * V_tot ≤
          certBA * (∑ i : Fin n, finV Q (shiftedAngle GS.FG b φ k i)) +
            certBA * (2 * chkEps * (n : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hV_err ha_nn
        dsimp only [V_tot]; linarith
      have hstep3 : certBA * V_tot - U_tot ≤
          (certBA * (∑ i : Fin n, finV Q (shiftedAngle GS.FG b φ k i)) -
            ∑ i : Fin n, finU Q (shiftedAngle GS.FG b φ k i)) +
            (2 * certBA + 3) * chkEps * (n : ℝ) := by
        dsimp only [U_tot]; linarith
      have hstep4 : certBC2 * (certBA * V_tot - U_tot) ≤
          certBC2 * (certBA * (∑ i : Fin n, finV Q (shiftedAngle GS.FG b φ k i)) -
            ∑ i : Fin n, finU Q (shiftedAngle GS.FG b φ k i)) +
            certBC2 * (2 * certBA + 3) * chkEps * (n : ℝ) := by
        have := mul_le_mul_of_nonneg_left hstep3 hc2_nn; linarith
      have hdiv_rw : (100 / (chkBBlk : ℝ)) * (n : ℝ) = 100 * (n : ℝ) / (chkBBlk : ℝ) := by ring
      have hexp_le : certBDelta * (n : ℝ) - ∑ r ∈ R, patU n π r + 4 * chkEps * (n : ℝ) ≤
          (100 + (4 * chkEps + 100 / (chkBBlk : ℝ) +
            certBC2 * (2 * certBA + 3) * chkEps) * (n : ℝ)) +
            ∑ i : Fin n, w2 (shiftedAngle GS.FG b φ k i) := by rw [hsum_w]; linarith
      have hpow_le : (2 : ℝ) ^ (certBDelta * (n : ℝ) - ∑ r ∈ R, patU n π r +
          4 * chkEps * (n : ℝ)) ≤
          (2 : ℝ) ^ (100 + (4 * chkEps + 100 / (chkBBlk : ℝ) +
            certBC2 * (2 * certBA + 3) * chkEps) * (n : ℝ)) *
            ∏ i : Fin n, (2 : ℝ) ^ (w2 (shiftedAngle GS.FG b φ k i)) := by
        rw [← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
      refine (mul_le_mul_of_nonneg_right hLN_le (sq_nonneg _)).trans ?_
      dsimp only [C_cap2]
      calc
        C_pre * (2 : ℝ) ^ (certBDelta * (n : ℝ) - ∑ r ∈ R, patU n π r +
            4 * chkEps * (n : ℝ)) * ‖fourierIntegrand GS.FG b φ ρ_s k‖ ^ 2
            ≤ C_pre * ((2 : ℝ) ^ (100 + (4 * chkEps + 100 / (chkBBlk : ℝ) +
                certBC2 * (2 * certBA + 3) * chkEps) * (n : ℝ)) *
                ∏ i : Fin n, (2 : ℝ) ^ (w2 (shiftedAngle GS.FG b φ k i))) *
              ‖fourierIntegrand GS.FG b φ ρ_s k‖ ^ 2 := by gcongr
        _ = _ := by ring
    · simp only [hpk, ↓reduceIte, mul_zero]
      exact mul_nonneg (by dsimp only [C_cap2, C_pre]; positivity)
        (mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ =>
          (Real.rpow_pos_of_pos (by norm_num) _).le))
  have hmse2 := checksum_unconditional_mse_bound GS.FG b ρ_s w2
    (by dsimp only [C_cap2, C_pre]; positivity) hmom2_nn hmom2 hG_lb _ hdom2
  refine hmse2.trans ?_
  dsimp only [C_cap2, C_pre]
  rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  have h2pow : (2 : ℝ) ^ (100 + (4 * chkEps + 100 / (chkBBlk : ℝ) +
      certBC2 * (2 * certBA + 3) * chkEps) * (n : ℝ) +
      (-certBEta + certBMomUb) * (n : ℝ)) ≤
      (2 : ℝ) ^ (100 : ℝ) * (2 : ℝ) ^ (-(5 / 100000 : ℝ) * (n : ℝ)) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    rw [certBC2_eq, certBA_eq, chkEps_eq, certBEta_eq, certBMomUb_eq]
    have hB_cast : (chkBBlk : ℝ) = 100000000 := by exact_mod_cast chkBBlk_eq
    rw [hB_cast]
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  calc
    192 * (Fintype.card ChkPat : ℝ) * 13 * 8 * 8 ^ chkBBlk * (n : ℝ) ^ (chkBBlk + 2) *
      (2 : ℝ) ^ (100 + (4 * chkEps + 100 / (chkBBlk : ℝ) +
        certBC2 * (2 * certBA + 3) * chkEps) * (n : ℝ) +
        (-certBEta + certBMomUb) * (n : ℝ))
        ≤ 192 * (Fintype.card ChkPat : ℝ) * 13 * 8 * 8 ^ chkBBlk * (n : ℝ) ^ (chkBBlk + 2) *
          ((2 : ℝ) ^ (100 : ℝ) * (2 : ℝ) ^ (-(5 / 100000 : ℝ) * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left h2pow (by positivity)
    _ = _ := by ring

private lemma chkTruncErr_pat_mse_le (GS : GroupSplit G Q) (b : Fin n → G) (ρ_s : G)
    (π : ChkPat) (hn_blk : chkBBlk ≤ n) (hn1 : 1 ≤ n)
    (hS : chkSplitS n π ≤ GS.maxS)
    (hG_lb : (2 : ℝ) ^ (certBEta * (n : ℝ)) ≤ (Fintype.card G : ℝ))
    (hG_match_ub : (Fintype.card G : ℝ) ≤ (2 : ℝ) ^ (n + 8) * (12 * (n : ℝ) ^ 2 + 1))
    (hQ_cert :
      (∑ x : ZMod Q, boxcarM2 (angQ Q x) *
        (2 : ℝ) ^ ((834 / 100 : ℝ) * (2876 / 100000 - finU Q x))) / (Q : ℝ) <
        (2 : ℝ) ^ (51753 / 100000 : ℝ) ∧
      (∑ x : ZMod Q, boxcarM2 (angQ Q x) *
        (2 : ℝ) ^ ((814 / 100 : ℝ) * ((2876 / 46007 : ℝ) * finV Q x - finU Q x))) / (Q : ℝ) <
        (2 : ℝ) ^ (51753 / 100000 : ℝ)) :
    unifAvg (fun ω : ChkCoins Q n => ‖chkTruncErr GS b ρ_s ω π‖ ^ 2) ≤
      192 * (Fintype.card ChkPat : ℝ) * 13 * 8 * 8 ^ chkBBlk *
        (2 : ℝ) ^ (100 : ℝ) * (n : ℝ) ^ (chkBBlk + 2) *
        (2 : ℝ) ^ (-(5 / 100000 : ℝ) * (n : ℝ)) := by
  have hG_pos : 0 < Fintype.card G := by
    have hpos : (0 : ℝ) < (Fintype.card G : ℝ) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hG_lb
    exact_mod_cast hpos
  by_cases hex : chkIsExact n π
  · have hz : ∀ ω : ChkCoins Q n, ‖chkTruncErr GS b ρ_s ω π‖ ^ 2 = 0 := fun ω => by
      unfold chkTruncErr
      split_ifs with hLπ
      · rw [chkPatternEst_def]; dsimp only
        split_ifs with hpos
        · have hmu_eq : chkMu GS b ω.1 ω.2.1 π = fun k =>
              ((chkMatchSet GS b ω.1 ω.2.1 π).filter (fun m => chkComb GS π m = k)).card :=
            funext fun k => chkMu_def GS b ω.1 ω.2.1 π k
          rw [hmu_eq, invMultSample_unbiased _ _ _ hpos, sub_self, norm_zero,
            zero_pow (by norm_num)]
        · have hcov0 : Finset.univ.filter (fun k : G => 0 < chkMu GS b ω.1 ω.2.1 π k) = ∅ := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, not_lt, Nat.le_zero]
            have hle : chkMu GS b ω.1 ω.2.1 π k ≤ (chkMatchSet GS b ω.1 ω.2.1 π).card := by
              rw [chkMu_def]; exact Finset.card_filter_le _ _
            omega
          rw [hcov0, Finset.sum_empty, zero_div, sub_self, norm_zero, zero_pow (by norm_num)]
      · simp
    simp_rw [hz, unifAvg_const]; positivity
  · let eAssoc : ChkCoins Q n ≃
        ((Fin n → ZMod Q) × (Fin (chkMaxBlockShifts n) → Fin n → ZMod Q)) ×
        (Fin (chkNumSamples n) → Fin (Nat.factorial (chkMaxMatchBound n))) :=
      (Equiv.prodAssoc _ _ _).symm
    rw [← unifAvg_equiv eAssoc.symm (fun ω : ChkCoins Q n => ‖chkTruncErr GS b ρ_s ω π‖ ^ 2)]
    simp only [eAssoc, Equiv.symm_symm, Equiv.prodAssoc_apply]
    rw [unifAvg_prod (fun (p : (Fin n → ZMod Q) ×
        (Fin (chkMaxBlockShifts n) → Fin n → ZMod Q))
      (samp : Fin (chkNumSamples n) → Fin (Nat.factorial (chkMaxMatchBound n))) =>
      ‖chkTruncErr GS b ρ_s (p.1, p.2, samp) π‖ ^ 2)]
    refine (unifAvg_le_of_pointwise fun p =>
      chkTruncErr_samp_avg_le GS b ρ_s π hex hS hG_pos hG_match_ub p).trans ?_
    rw [unifAvg_prod (fun (φ : Fin n → ZMod Q)
      (_ : Fin (chkMaxBlockShifts n) → Fin n → ZMod Q) =>
      (1 / ((Fintype.card G : ℝ) ^ 2)) *
        ∑ k : G, (chkPatLcap n π / (chkNumSamples n : ℝ)) *
          (letI := Classical.propDecidable (patternOf (shiftedAngle GS.FG b φ k) = π)
           if patternOf (shiftedAngle GS.FG b φ k) = π then
             ‖fourierIntegrand GS.FG b φ ρ_s k‖ ^ 2 else 0))]
    simp_rw [unifAvg_const]
    rw [unifAvg_eq_unifExp]
    have hBv : 0 < certBVcap * (n : ℝ) := by
      rw [certBVcap_eq]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      positivity
    have hdic := selectBlocks_dichotomy (patU n π) (patV n π) (patV_nonneg n π) hBv
    have hR_eq : chkActiveBlocks n π = selectBlocks (patU n π) (patV n π) (certBVcap * (n : ℝ)) :=
      chkActiveBlocks_def n π
    have hU_lt : ∑ r ∈ chkActiveBlocks n π, patU n π r <
        certBDelta * (n : ℝ) - 100 * ((n / chkBBlk + 1 : ℕ) : ℝ) :=
      not_le.mp (mt (chkIsExact_iff n π).mpr hex)
    have hLN_le : chkPatLcap n π / (chkNumSamples n : ℝ) ≤
        (192 * (Fintype.card ChkPat : ℝ) * 13 * 8 * 8 ^ chkBBlk * (n : ℝ) ^ (chkBBlk + 2)) *
          (2 : ℝ) ^ (certBDelta * (n : ℝ) - ∑ r ∈ chkActiveBlocks n π, patU n π r +
            4 * chkEps * (n : ℝ)) := by
      unfold chkPatLcap chkPatLexp
      have h12 : 12 * (n : ℝ) ^ 2 + 1 ≤ 13 * (n : ℝ) ^ 2 := by
        have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        nlinarith
      have hNs_ge := chkNumSamples_ge n
      have hNs_pos : (0 : ℝ) < (2 : ℝ) ^ (certBTau * (n : ℝ)) :=
        Real.rpow_pos_of_pos (by norm_num) _
      calc
        192 * (Fintype.card ChkPat : ℝ) *
          ((8 * (n : ℝ)) ^ chkBBlk * (8 * (12 * (n : ℝ) ^ 2 + 1)) *
            (2 : ℝ) ^ ((certBEta + 4 * chkEps) * (n : ℝ) -
              ∑ r ∈ chkActiveBlocks n π, patU n π r)) /
          (chkNumSamples n : ℝ)
            ≤ 192 * (Fintype.card ChkPat : ℝ) *
              ((8 * (n : ℝ)) ^ chkBBlk * (8 * (13 * (n : ℝ) ^ 2)) *
                (2 : ℝ) ^ ((certBEta + 4 * chkEps) * (n : ℝ) -
                  ∑ r ∈ chkActiveBlocks n π, patU n π r)) /
              (2 : ℝ) ^ (certBTau * (n : ℝ)) :=
              div_le_div₀ (by positivity) (by gcongr) hNs_pos hNs_ge
        _ = (192 * (Fintype.card ChkPat : ℝ) * 13 * 8 * 8 ^ chkBBlk * (n : ℝ) ^ (chkBBlk + 2)) *
              ((2 : ℝ) ^ ((certBEta + 4 * chkEps) * (n : ℝ) -
                ∑ r ∈ chkActiveBlocks n π, patU n π r) /
              (2 : ℝ) ^ (certBTau * (n : ℝ))) := by rw [mul_pow, pow_add]; ring
        _ = _ := by
              rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
              congr 2; rw [certBEta_eq, certBTau_eq, certBDelta_eq]; ring
    rcases hdic.2 with hcase1 | ⟨rStar, _, hVsel_gt, hratio⟩
    · rw [← hR_eq] at hcase1
      exact chkTruncErr_regime1_le GS b ρ_s π hn_blk hG_lb hU_lt hcase1 hLN_le hQ_cert.1
    · rw [← hR_eq] at hratio
      exact chkTruncErr_regime2_le GS b ρ_s π hn_blk hn1 hG_lb hU_lt rStar hVsel_gt hratio
        hLN_le hQ_cert.2

/-- **Main Phase 5 Theorem (`checksumAlg_spec`):**
There exist absolute constants `n₀, Q₀` (independent of `G, Q, b, ρ`) such that for all `n >= n₀`,
`Q >= Q₀`, `N_tgt <= 12 * n^2 + 1`, and any `GroupSplit G Q` with
`2^{η_B n} <= |G| <= 4 * (12 n^2 + 1) * 2^{η_B n}`, `splitPoly <= 12 n^2 + 1`, and
`2^{τ_B n} <= maxS`:
on the single finite product probability space `ChkCoins Q n`, the probability that Phase 5
aborts or incurs error `>= 1 / 4` on ANY target `ρ s` is at most `1 / 32`. -/
theorem checksumAlg_spec :
    ∃ (n₀ Q₀ : ℕ), 0 < Q₀ ∧ ∀ {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
      {Q n N_tgt : ℕ} [NeZero Q] (GS : GroupSplit G Q) (b : Fin n → G) (ρ : Fin N_tgt → G),
      n₀ ≤ n → Q₀ ≤ Q → N_tgt ≤ 12 * n ^ 2 + 1 →
      GS.splitPoly ≤ 12 * n ^ 2 + 1 →
      (2 : ℝ) ^ (certBEta * (n : ℝ)) ≤ (Fintype.card G : ℝ) →
      (Fintype.card G : ℝ) ≤ 4 * (12 * (n : ℝ) ^ 2 + 1) * (2 : ℝ) ^ (certBEta * (n : ℝ)) →
      (2 : ℝ) ^ (certBTau * (n : ℝ)) ≤ (GS.maxS : ℝ) →
      unifProb (fun ω : ChkCoins Q n =>
        (checksumAlg GS b ρ ω).1 = true ∨
        ∃ s : Fin N_tgt, (1 / 4 : ℝ) ≤ ‖(checksumAlg GS b ρ ω).2 s - binChecksum b ω.1 (ρ s)‖) ≤
        1 / 32 := by
  classical
  obtain ⟨Q₀, hQ₀_pos, hQ₀⟩ := boxcar10_finite_circle_lemma_3_2_certB
  have hcov_rate : (0 : ℝ) < 2 / Real.log 2 - certBEta := by
    have hln2 : Real.log 2 < 7 / 10 := Real.log_two_lt_d9.trans (by norm_num)
    have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hdiv : (2 : ℝ) / (7 / 10 : ℝ) < 2 / Real.log 2 :=
      div_lt_div_of_pos_left (by norm_num) hln2_pos hln2
    rw [certBEta_eq]; linarith
  obtain ⟨n₁, hn₁⟩ := poly_mul_neg_two_rpow_eventually_le
    (52 * (Fintype.card ChkPat : ℝ) * (chkBBlk : ℝ)) 2
    (by positivity) hcov_rate (by norm_num : (0 : ℝ) < 1 / 192)
  set C_mse : ℝ := 16 * 192 * (Fintype.card ChkPat : ℝ) ^ 3 * 13 * 13 * 8 *
    8 ^ chkBBlk * (2 : ℝ) ^ (100 : ℝ)
  obtain ⟨n₂, hn₂⟩ := poly_mul_neg_two_rpow_eventually_le
    C_mse (chkBBlk + 4) (by positivity) (by norm_num : (0 : ℝ) < 5 / 100000)
    (by norm_num : (0 : ℝ) < 1 / 192)
  let n₀ := max (max (chkBBlk * (24576 * 100000000000000 + 1)) 40) (max n₁ n₂)
  refine ⟨n₀, Q₀, hQ₀_pos, fun {G} _ _ _ {Q n N_tgt} _ GS b ρ hn hQ hNt hpoly hG_lb hG_ub
    hmaxS => ?_⟩
  have hn_blk_big : chkBBlk * (24576 * 100000000000000 + 1) ≤ n :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn_blk : chkBBlk ≤ n :=
    le_trans (Nat.le_mul_of_pos_right chkBBlk (by norm_num)) hn_blk_big
  have hn40 : 40 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn1 : 1 ≤ n := le_trans (by decide : 1 ≤ 40) hn40
  have hn_n1 : n₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn_n2 : n₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hS_le : ∀ π : ChkPat, chkSplitS n π ≤ GS.maxS := fun π => by
    have h1 := (chkSplitS_bounds hn40 π).2.2
    exact_mod_cast (h1.trans hmaxS)
  have hG_pos : 0 < Fintype.card G := by
    have hpos : (0 : ℝ) < (Fintype.card G : ℝ) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hG_lb
    exact_mod_cast hpos
  have hG_match_ub : (Fintype.card G : ℝ) ≤ (2 : ℝ) ^ (n + 8) * (12 * (n : ℝ) ^ 2 + 1) := by
    refine hG_ub.trans ?_
    have hpow : 4 * (2 : ℝ) ^ (certBEta * (n : ℝ)) ≤ (2 : ℝ) ^ (n + 8) := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [h4, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      rw [certBEta_eq]; push_cast; linarith
    have hnn : (0 : ℝ) ≤ 12 * (n : ℝ) ^ 2 + 1 := by positivity
    calc
      4 * (12 * (n : ℝ) ^ 2 + 1) * (2 : ℝ) ^ (certBEta * (n : ℝ))
          = (4 * (2 : ℝ) ^ (certBEta * (n : ℝ))) * (12 * (n : ℝ) ^ 2 + 1) := by ring
      _ ≤ (2 : ℝ) ^ (n + 8) * (12 * (n : ℝ) ^ 2 + 1) := mul_le_mul_of_nonneg_right hpow hnn
  have hQ_cert := hQ₀ Q hQ
  let BadWork (ω : ChkCoins Q n) : Prop := chkWorkCap n N_tgt < chkRawWork GS b N_tgt ω
  let BadCov (ω : ChkCoins Q n) : Prop :=
    ∃ π : ChkPat, ∃ k : G,
      patternOf (shiftedAngle GS.FG b ω.1 k) = π ∧ chkMu GS b ω.1 ω.2.1 π k = 0
  let BadL (ω : ChkCoins Q n) : Prop :=
    ∃ π : ChkPat, chkPatLcap n π < ((chkMatchSet GS b ω.1 ω.2.1 π).card : ℝ)
  let BadErr (ω : ChkCoins Q n) : Prop :=
    ∃ s : Fin N_tgt, (1 / 4 : ℝ) ≤ ‖∑ π : ChkPat, chkTruncErr GS b (ρ s) ω π‖
  -- Step 1: Failure implies `BadWork ∨ BadCov ∨ BadL ∨ BadErr`:
  have hcover : ∀ ω : ChkCoins Q n,
      ((checksumAlg GS b ρ ω).1 = true ∨
        ∃ s : Fin N_tgt, (1 / 4 : ℝ) ≤ ‖(checksumAlg GS b ρ ω).2 s - binChecksum b ω.1 (ρ s)‖) →
      BadWork ω ∨ BadCov ω ∨ BadL ω ∨ BadErr ω := by
    intro ω hfail
    by_cases hw : BadWork ω
    · exact Or.inl hw
    · by_cases hc : BadCov ω
      · exact Or.inr (Or.inl hc)
      · by_cases hl : BadL ω
        · exact Or.inr (Or.inr (Or.inl hl))
        · right; right; right
          have hle_work : chkRawWork GS b N_tgt ω ≤ chkWorkCap n N_tgt := not_lt.mp hw
          rw [checksumAlg_of_le GS b ρ ω hle_work] at hfail
          rcases hfail with hab | ⟨s, hs⟩
          · cases hab
          · refine ⟨s, ?_⟩
            have hsum_cov : ∑ π : ChkPat,
                (∑ k ∈ Finset.univ.filter (fun k : G => 0 < chkMu GS b ω.1 ω.2.1 π k),
                  chkPatIntegrand GS b ω.1 (ρ s) π k) / (Fintype.card G : ℂ) =
                binChecksum b ω.1 (ρ s) := by
              rw [← Finset.sum_div]
              have hpat_eq : ∀ π : ChkPat,
                  ∑ k ∈ Finset.univ.filter (fun k : G => 0 < chkMu GS b ω.1 ω.2.1 π k),
                    chkPatIntegrand GS b ω.1 (ρ s) π k =
                  ∑ k : G, chkPatIntegrand GS b ω.1 (ρ s) π k := fun π => by
                refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk_not => ?_
                have hmu0 : chkMu GS b ω.1 ω.2.1 π k = 0 := by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt,
                    Nat.le_zero] at hk_not
                  exact hk_not
                rw [chkPatIntegrand_def]
                split_ifs with hpk
                · exfalso; exact hc ⟨π, k, hpk, hmu0⟩
                · rfl
              simp_rw [hpat_eq]
              rw [Finset.sum_comm]
              have hk_sum : ∀ k : G,
                  ∑ π : ChkPat, chkPatIntegrand GS b ω.1 (ρ s) π k =
                  fourierIntegrand GS.FG b ω.1 (ρ s) k := fun k => by
                simp_rw [chkPatIntegrand_def]
                rw [Finset.sum_eq_single (patternOf (shiftedAngle GS.FG b ω.1 k))]
                · simp
                · intro π _ hne; simp [Ne.symm hne]
                · intro hnot; exact absurd (Finset.mem_univ _) hnot
              simp_rw [hk_sum, ← fourier_inversion_checksum GS.FG b ω.1 (ρ s)]
              have hGc : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hG_pos.ne'
              field_simp [hGc]
            have hdiff : ∑ π : ChkPat, chkTruncErr GS b (ρ s) ω π =
                (∑ π : ChkPat, chkPatternEst GS b (ρ s) π ω) - binChecksum b ω.1 (ρ s) := by
              have hterm : ∀ π : ChkPat, chkTruncErr GS b (ρ s) ω π =
                  chkPatternEst GS b (ρ s) π ω -
                    (∑ k ∈ Finset.univ.filter (fun k : G => 0 < chkMu GS b ω.1 ω.2.1 π k),
                      chkPatIntegrand GS b ω.1 (ρ s) π k) / (Fintype.card G : ℂ) := fun π => by
                have hLπ : ((chkMatchSet GS b ω.1 ω.2.1 π).card : ℝ) ≤ chkPatLcap n π :=
                  not_lt.mp fun hgt => hl ⟨π, hgt⟩
                unfold chkTruncErr; simp [hLπ]
              simp_rw [hterm, Finset.sum_sub_distrib, hsum_cov]
            rw [hdiff]; exact hs
  -- Step 2: `Pr[BadWork] <= 1 / 96`:
  have hP_work : unifProb BadWork ≤ 1 / 96 := by
    refine (unifProb_mono fun ω hω => le_of_lt hω).trans ?_
    refine (unifProb_markov (chkRawWork_nonneg GS b N_tgt) (chkWorkCap_pos n N_tgt)).trans ?_
    have hexp := expected_chkRawWork_le GS b N_tgt hn40 hpoly hS_le hG_ub
    rw [chkWorkCap_def]
    have hEpos : 0 < chkWorkExpBound n N_tgt := by
      have := chkWorkCap_pos n N_tgt; rw [chkWorkCap_def] at this; linarith
    calc
      unifAvg (chkRawWork GS b N_tgt) / (96 * chkWorkExpBound n N_tgt)
          ≤ chkWorkExpBound n N_tgt / (96 * chkWorkExpBound n N_tgt) :=
            div_le_div_of_nonneg_right hexp (by positivity)
      _ = 1 / 96 := by field_simp [hEpos.ne']
  -- Step 3: `Pr[BadCov] <= 1 / 192`:
  have hP_cov : unifProb BadCov ≤ 1 / 192 := by
    rw [unifProb_prod (fun (φ : Fin n → ZMod Q)
        (p2 : (Fin (chkMaxBlockShifts n) → Fin n → ZMod Q) ×
          (Fin (chkNumSamples n) → Fin (Nat.factorial (chkMaxMatchBound n)))) =>
        ∃ π : ChkPat, ∃ k : G,
          patternOf (shiftedAngle GS.FG b φ k) = π ∧ chkMu GS b φ p2.1 π k = 0)]
    have hinner : ∀ φ : Fin n → ZMod Q,
        unifProb (fun p2 : (Fin (chkMaxBlockShifts n) → Fin n → ZMod Q) ×
          (Fin (chkNumSamples n) → Fin (Nat.factorial (chkMaxMatchBound n))) =>
          ∃ π : ChkPat, ∃ k : G,
            patternOf (shiftedAngle GS.FG b φ k) = π ∧ chkMu GS b φ p2.1 π k = 0) ≤
        1 / 192 := fun φ => by
      rw [unifProb_prod_fst (fun θ : Fin (chkMaxBlockShifts n) → Fin n → ZMod Q =>
        ∃ π : ChkPat, ∃ k : G,
          patternOf (shiftedAngle GS.FG b φ k) = π ∧ chkMu GS b φ θ π k = 0)]
      refine (checksum_coverage_fail_prob_le GS b φ hn_blk_big hS_le).trans ?_
      have hexp_eq : Real.exp (-2 * (n : ℝ)) = (2 : ℝ) ^ (-(2 / Real.log 2) * (n : ℝ)) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hln2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
        congr 1; field_simp [hln2]
      have h12 : 4 * (12 * (n : ℝ) ^ 2 + 1) ≤ 52 * (n : ℝ) ^ 2 := by
        have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        have hsq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
          rw [← one_pow 2]; exact pow_le_pow_left₀ (by norm_num) hnR 2
        linarith
      calc
        (Fintype.card ChkPat : ℝ) * (chkBBlk : ℝ) * (Fintype.card G : ℝ) *
            Real.exp (-2 * (n : ℝ))
            ≤ (Fintype.card ChkPat : ℝ) * (chkBBlk : ℝ) *
                (4 * (12 * (n : ℝ) ^ 2 + 1) * (2 : ℝ) ^ (certBEta * (n : ℝ))) *
                (2 : ℝ) ^ (-(2 / Real.log 2) * (n : ℝ)) := by
              rw [hexp_eq]; gcongr
        _ ≤ (52 * (Fintype.card ChkPat : ℝ) * (chkBBlk : ℝ)) * (n : ℝ) ^ 2 *
              (2 : ℝ) ^ (-(2 / Real.log 2 - certBEta) * (n : ℝ)) := by
              have hmul : (2 : ℝ) ^ (certBEta * (n : ℝ)) *
                  (2 : ℝ) ^ (-(2 / Real.log 2) * (n : ℝ)) =
                  (2 : ℝ) ^ (-(2 / Real.log 2 - certBEta) * (n : ℝ)) := by
                rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
              calc
                (Fintype.card ChkPat : ℝ) * (chkBBlk : ℝ) *
                  (4 * (12 * (n : ℝ) ^ 2 + 1) * (2 : ℝ) ^ (certBEta * (n : ℝ))) *
                  (2 : ℝ) ^ (-(2 / Real.log 2) * (n : ℝ))
                    = (Fintype.card ChkPat : ℝ) * (chkBBlk : ℝ) * (4 * (12 * (n : ℝ) ^ 2 + 1)) *
                      ((2 : ℝ) ^ (certBEta * (n : ℝ)) *
                        (2 : ℝ) ^ (-(2 / Real.log 2) * (n : ℝ))) := by ring
                _ ≤ (Fintype.card ChkPat : ℝ) * (chkBBlk : ℝ) * (52 * (n : ℝ) ^ 2) *
                      (2 : ℝ) ^ (-(2 / Real.log 2 - certBEta) * (n : ℝ)) := by
                      rw [hmul]; gcongr
                _ = _ := by ring
        _ ≤ 1 / 192 := hn₁ n hn_n1
    exact (unifAvg_le_of_pointwise hinner).trans_eq (unifAvg_const _)
  -- Step 4: `Pr[BadL] <= 1 / 192`:
  have hP_L : unifProb BadL ≤ 1 / 192 := chkBadL_prob_le GS b hn1 hS_le hG_ub
  -- Step 5: `Pr[BadErr] <= 1 / 192`:
  have hP_err : unifProb BadErr ≤ 1 / 192 := by
    refine (unifProb_exists_le _).trans ?_
    set mse_ub : ℝ := 192 * (Fintype.card ChkPat : ℝ) * 13 * 8 * 8 ^ chkBBlk *
      (2 : ℝ) ^ (100 : ℝ) * (n : ℝ) ^ (chkBBlk + 2) * (2 : ℝ) ^ (-(5 / 100000 : ℝ) * (n : ℝ))
    have hs_bd : ∀ s : Fin N_tgt,
        unifProb (fun ω : ChkCoins Q n =>
          (1 / 4 : ℝ) ≤ ‖∑ π : ChkPat, chkTruncErr GS b (ρ s) ω π‖) ≤
        ((Fintype.card ChkPat : ℝ) ^ 2 * mse_ub) / (1 / 4 : ℝ) ^ 2 := fun s => by
      have hcard_pos : 0 < Fintype.card (ChkCoins Q n) := Fintype.card_pos
      have hmark := pattern_sum_error_markov hcard_pos (chkTruncErr GS b (ρ s))
        (mse_ub := mse_ub) (eps_err := 1 / 4) (by norm_num) (fun π => by
          rw [← unifAvg_def]
          exact chkTruncErr_pat_mse_le GS b (ρ s) π hn_blk hn1 (hS_le π) hG_lb hG_match_ub
            ⟨hQ_cert.1, hQ_cert.2.1⟩)
      rw [unifProb_eq_card_div]
      exact hmark
    have hNtR : (N_tgt : ℝ) ≤ 13 * (n : ℝ) ^ 2 := by
      have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hsq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
        rw [← one_pow 2]; exact pow_le_pow_left₀ (by norm_num) hnR 2
      have h1 : (N_tgt : ℝ) ≤ 12 * (n : ℝ) ^ 2 + 1 := by exact_mod_cast hNt
      linarith
    calc
      ∑ s : Fin N_tgt, unifProb (fun ω : ChkCoins Q n =>
          (1 / 4 : ℝ) ≤ ‖∑ π : ChkPat, chkTruncErr GS b (ρ s) ω π‖)
          ≤ ∑ _s : Fin N_tgt, ((Fintype.card ChkPat : ℝ) ^ 2 * mse_ub) / (1 / 4 : ℝ) ^ 2 :=
            Finset.sum_le_sum fun s _ => hs_bd s
      _ = (N_tgt : ℝ) * (((Fintype.card ChkPat : ℝ) ^ 2 * mse_ub) / (1 / 4 : ℝ) ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (13 * (n : ℝ) ^ 2) * (((Fintype.card ChkPat : ℝ) ^ 2 * mse_ub) / (1 / 4 : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hNtR (by dsimp only [mse_ub]; positivity)
      _ = C_mse * (n : ℝ) ^ (chkBBlk + 4) * (2 : ℝ) ^ (-(5 / 100000 : ℝ) * (n : ℝ)) := by
            dsimp only [C_mse, mse_ub]
            rw [show chkBBlk + 4 = (chkBBlk + 2) + 2 by omega, pow_add]
            ring
      _ ≤ 1 / 192 := hn₂ n hn_n2
  -- Step 6: Union bound (`1/96 + 1/192 + 1/192 + 1/192 = 5/192 <= 1/32`):
  have hunion : unifProb (fun ω : ChkCoins Q n =>
      BadWork ω ∨ BadCov ω ∨ BadL ω ∨ BadErr ω) ≤
      unifProb BadWork + unifProb BadCov + unifProb BadL + unifProb BadErr := by
    have h1 := unifProb_or_le BadWork (fun ω => BadCov ω ∨ BadL ω ∨ BadErr ω)
    have h2 := unifProb_or_le BadCov (fun ω => BadL ω ∨ BadErr ω)
    have h3 := unifProb_or_le BadL BadErr
    linarith
  exact (unifProb_mono hcover).trans (hunion.trans (by linarith))

end Correctness

end Papers.subset_sum_product_0488
