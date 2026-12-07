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
public import Papers.subset_sum_product_0488.BoxcarFiniteCircle
public import Papers.subset_sum_product_0488.ChecksumEstimator

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Boxcar-10 Global Bounds, Group Splittings, Block Quantization & Greedy Selection

Provides the structural ingredients for the concrete Phase 5 Fourier checksum estimator
(`ChecksumAlgorithm.lean`):
1. Uniform global bounds on the Boxcar-10 finite-circle filtering quantities (`|boxcarR|, |boxcarS|
   ≤ 4`, `|log_2(finfStar)|, |log_2(fingStar)| ≤ 16`, `|log_2(finK)| ≤ 32`, `0 ≤ finD ≤ 32`,
   `|finA|, |finE| ≤ 16`, `|finU| ≤ 64`, `0 ≤ finV ≤ 96`) valid for ALL `Q ≥ 1`.
2. Elementary polynomial-vs-exponential bound `pow_le_const_mul_two_rpow` (`∀ K δ > 0, ∃ C > 0,
   ∀ n, n^K ≤ C * 2^(δ * n)`).
3. `GroupSplit G Q` packaging MitM additive group decompositions `H × L → G` together with
   concrete instantiations `groupSplitZMod` (`ZMod P`) and `groupSplitZModProd`
   (`ZMod (P - 1) × ZMod M₂`).
4. Deterministic `chkBBlk`-block partition of `Fin n`, quantized pattern space `ChkPat`, and
   exact greedy fractional-knapsack block selection `selectBlocks` proving the two-regime
   Cert B domination dichotomy (`selectBlocks_sampled_dichotomy`).
-/

public section

namespace Papers.subset_sum_product_0488

open scoped BigOperators

/-! ### Part 1: Uniform Global Bounds on Boxcar-10 Finite-Circle Quantities -/

lemma boxcarR_abs_le_four (x : ℝ) : |boxcarR x| ≤ 4 := by
  unfold boxcarR
  calc
    |∑ j : Fin 10, ((boxcarRCoeff j.1 : ℝ) / 1000) * Real.cos (((j.1 + 1 : ℕ) : ℝ) * x)|
        ≤ ∑ j : Fin 10,
            |((boxcarRCoeff j.1 : ℝ) / 1000) * Real.cos (((j.1 + 1 : ℕ) : ℝ) * x)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin 10, |(boxcarRCoeff j.1 : ℝ) / 1000| := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    _ ≤ 4 := by
          simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
            boxcarRCoeff]
          norm_num

lemma boxcarS_abs_le_four (x : ℝ) : |boxcarS x| ≤ 4 := by
  unfold boxcarS
  calc
    |∑ j : Fin 10, ((boxcarSCoeff j.1 : ℝ) / 1000) * Real.cos (((j.1 + 1 : ℕ) : ℝ) * x)|
        ≤ ∑ j : Fin 10,
            |((boxcarSCoeff j.1 : ℝ) / 1000) * Real.cos (((j.1 + 1 : ℕ) : ℝ) * x)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin 10, |(boxcarSCoeff j.1 : ℝ) / 1000| := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    _ ≤ 4 := by
          simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
            boxcarSCoeff]
          norm_num

lemma boxcarF_bounds (x : ℝ) : (2 : ℝ) ^ (-4 : ℝ) ≤ boxcarF x ∧ boxcarF x ≤ (2 : ℝ) ^ (4 : ℝ) := by
  have h := abs_le.mp (boxcarR_abs_le_four x)
  unfold boxcarF
  exact ⟨Real.rpow_le_rpow_of_exponent_le (by norm_num) h.1,
    Real.rpow_le_rpow_of_exponent_le (by norm_num) h.2⟩

lemma boxcarG_bounds (x : ℝ) : (2 : ℝ) ^ (-4 : ℝ) ≤ boxcarG x ∧ boxcarG x ≤ (2 : ℝ) ^ (4 : ℝ) := by
  have h := abs_le.mp (boxcarS_abs_le_four x)
  unfold boxcarG
  exact ⟨Real.rpow_le_rpow_of_exponent_le (by norm_num) h.1,
    Real.rpow_le_rpow_of_exponent_le (by norm_num) h.2⟩

lemma boxcarFk_bounds (x : ℝ) :
    (2 : ℝ) ^ (-8 : ℝ) ≤ boxcarFk x ∧ boxcarFk x ≤ (2 : ℝ) ^ (8 : ℝ) := by
  have h := abs_le.mp (boxcarR_abs_le_four x)
  unfold boxcarFk boxcarKappa
  exact ⟨Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith),
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)⟩

lemma boxcarGk_bounds (x : ℝ) :
    (2 : ℝ) ^ (-8 : ℝ) ≤ boxcarGk x ∧ boxcarGk x ≤ (2 : ℝ) ^ (8 : ℝ) := by
  have h := abs_le.mp (boxcarS_abs_le_four x)
  unfold boxcarGk boxcarKappa
  exact ⟨Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith),
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)⟩

private lemma avg_zmod_bounds {Q : ℕ} [NeZero Q] {f : ZMod Q → ℝ} {lo hi : ℝ}
    (h : ∀ w, lo ≤ f w ∧ f w ≤ hi) :
    lo ≤ (∑ w : ZMod Q, f w) / (Q : ℝ) ∧ (∑ w : ZMod Q, f w) / (Q : ℝ) ≤ hi := by
  have hQ : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (NeZero.pos Q)
  constructor
  · rw [le_div_iff₀ hQ]
    calc
      lo * (Q : ℝ) = ∑ _w : ZMod Q, lo := by
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ w : ZMod Q, f w := Finset.sum_le_sum fun w _ => (h w).1
  · rw [div_le_iff₀ hQ]
    calc
      ∑ w : ZMod Q, f w ≤ ∑ _w : ZMod Q, hi := Finset.sum_le_sum fun w _ => (h w).2
      _ = hi * (Q : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_comm]

private lemma logb_two_abs_le_of_bounds {v B : ℝ}
    (hlo : (2 : ℝ) ^ (-B) ≤ v) (hhi : v ≤ (2 : ℝ) ^ B) :
    |Real.logb 2 v| ≤ B := by
  have hv : 0 < v := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hlo
  rw [abs_le]
  constructor
  · have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (Real.rpow_pos_of_pos (by norm_num) (-B)) hlo
    rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h1
  · have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hv hhi
    rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h2

section FiniteCircleBounds

variable (Q : ℕ) [NeZero Q]

lemma finfStar_pos (y : ZMod Q) : 0 < finfStar Q y := by
  have hQ : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (NeZero.pos Q)
  unfold finfStar finZfk
  exact div_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (div_pos (Finset.sum_pos (fun _ _ => Real.rpow_pos_of_pos (by norm_num) _)
      Finset.univ_nonempty) hQ)

lemma fingStar_pos (w : ZMod Q) : 0 < fingStar Q w := by
  have hQ : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (NeZero.pos Q)
  unfold fingStar finZgk
  exact div_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (div_pos (Finset.sum_pos (fun _ _ => Real.rpow_pos_of_pos (by norm_num) _)
      Finset.univ_nonempty) hQ)

lemma finfStar_avg : (∑ y : ZMod Q, finfStar Q y) / (Q : ℝ) = 1 := by
  have hQ : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (NeZero.pos Q)
  have hZ : 0 < finZfk Q := div_pos (Finset.sum_pos (fun _ _ =>
    Real.rpow_pos_of_pos (by norm_num) _) Finset.univ_nonempty) hQ
  unfold finfStar
  rw [← Finset.sum_div, div_right_comm]
  exact div_self hZ.ne'

lemma fingStar_avg : (∑ w : ZMod Q, fingStar Q w) / (Q : ℝ) = 1 := by
  have hQ : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (NeZero.pos Q)
  have hZ : 0 < finZgk Q := div_pos (Finset.sum_pos (fun _ _ =>
    Real.rpow_pos_of_pos (by norm_num) _) Finset.univ_nonempty) hQ
  unfold fingStar
  rw [← Finset.sum_div, div_right_comm]
  exact div_self hZ.ne'

lemma finK_pos (x w : ZMod Q) : 0 < finK Q x w := by
  have hQ : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (NeZero.pos Q)
  have hf : ∀ y, 0 < finf Q y := fun y =>
    div_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (div_pos (Finset.sum_pos (fun _ _ => Real.rpow_pos_of_pos (by norm_num) _)
        Finset.univ_nonempty) hQ)
  have hg : ∀ y, 0 < fing Q y := fun y =>
    div_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (div_pos (Finset.sum_pos (fun _ _ => Real.rpow_pos_of_pos (by norm_num) _)
        Finset.univ_nonempty) hQ)
  unfold finK finQ
  exact div_pos (mul_pos (hf _) (hg _))
    (div_pos (Finset.sum_pos (fun _ _ => mul_pos (hf _) (hg _)) Finset.univ_nonempty) hQ)

lemma finK_avg (x : ZMod Q) : (∑ w : ZMod Q, finK Q x w) / (Q : ℝ) = 1 := by
  have hQ : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (NeZero.pos Q)
  have hf : ∀ y, 0 < finf Q y := fun y =>
    div_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (div_pos (Finset.sum_pos (fun _ _ => Real.rpow_pos_of_pos (by norm_num) _)
        Finset.univ_nonempty) hQ)
  have hg : ∀ y, 0 < fing Q y := fun y =>
    div_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (div_pos (Finset.sum_pos (fun _ _ => Real.rpow_pos_of_pos (by norm_num) _)
        Finset.univ_nonempty) hQ)
  have hfinQ : 0 < finQ Q x :=
    div_pos (Finset.sum_pos (fun _ _ => mul_pos (hf _) (hg _)) Finset.univ_nonempty) hQ
  unfold finK
  rw [← Finset.sum_div, div_right_comm]
  exact div_self hfinQ.ne'

lemma abs_logb_finfStar_le (y : ZMod Q) : |Real.logb 2 (finfStar Q y)| ≤ 16 := by
  have hZ := avg_zmod_bounds (Q := Q) (fun w => boxcarFk_bounds (angQ Q w))
  have hF := boxcarFk_bounds (angQ Q y)
  have hZlo : (0 : ℝ) < (2 : ℝ) ^ (-8 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hZhi : (0 : ℝ) < (2 : ℝ) ^ (8 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hZpos : 0 < finZfk Q := lt_of_lt_of_le hZlo hZ.1
  refine logb_two_abs_le_of_bounds ?_ ?_
  · calc
      (2 : ℝ) ^ (-16 : ℝ) = (2 : ℝ) ^ (-8 : ℝ) / (2 : ℝ) ^ (8 : ℝ) := by
        rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]; norm_num
      _ ≤ boxcarFk (angQ Q y) / finZfk Q := div_le_div₀ (hZlo.le.trans hF.1) hF.1 hZpos hZ.2
  · calc
      boxcarFk (angQ Q y) / finZfk Q ≤ (2 : ℝ) ^ (8 : ℝ) / (2 : ℝ) ^ (-8 : ℝ) :=
        div_le_div₀ hZhi.le hF.2 hZlo hZ.1
      _ = (2 : ℝ) ^ (16 : ℝ) := by
        rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]; norm_num

lemma abs_logb_fingStar_le (w : ZMod Q) : |Real.logb 2 (fingStar Q w)| ≤ 16 := by
  have hZ := avg_zmod_bounds (Q := Q) (fun u => boxcarGk_bounds (angQ Q u))
  have hG := boxcarGk_bounds (angQ Q w)
  have hZlo : (0 : ℝ) < (2 : ℝ) ^ (-8 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hZhi : (0 : ℝ) < (2 : ℝ) ^ (8 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hZpos : 0 < finZgk Q := lt_of_lt_of_le hZlo hZ.1
  refine logb_two_abs_le_of_bounds ?_ ?_
  · calc
      (2 : ℝ) ^ (-16 : ℝ) = (2 : ℝ) ^ (-8 : ℝ) / (2 : ℝ) ^ (8 : ℝ) := by
        rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]; norm_num
      _ ≤ boxcarGk (angQ Q w) / finZgk Q := div_le_div₀ (hZlo.le.trans hG.1) hG.1 hZpos hZ.2
  · calc
      boxcarGk (angQ Q w) / finZgk Q ≤ (2 : ℝ) ^ (8 : ℝ) / (2 : ℝ) ^ (-8 : ℝ) :=
        div_le_div₀ hZhi.le hG.2 hZlo hZ.1
      _ = (2 : ℝ) ^ (16 : ℝ) := by
        rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]; norm_num

lemma abs_logb_finK_le (x w : ZMod Q) : |Real.logb 2 (finK Q x w)| ≤ 32 := by
  have hZf := avg_zmod_bounds (Q := Q) (fun u => boxcarF_bounds (angQ Q u))
  have hZg := avg_zmod_bounds (Q := Q) (fun u => boxcarG_bounds (angQ Q u))
  have h4lo : (0 : ℝ) < (2 : ℝ) ^ (-4 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have h4hi : (0 : ℝ) < (2 : ℝ) ^ (4 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hZfpos : 0 < finZf Q := lt_of_lt_of_le h4lo hZf.1
  have hZgpos : 0 < finZg Q := lt_of_lt_of_le h4lo hZg.1
  have hf_bds : ∀ y, (2 : ℝ) ^ (-8 : ℝ) ≤ finf Q y ∧ finf Q y ≤ (2 : ℝ) ^ (8 : ℝ) := fun y => by
    have hF := boxcarF_bounds (angQ Q y)
    constructor
    · calc
        (2 : ℝ) ^ (-8 : ℝ) = (2 : ℝ) ^ (-4 : ℝ) / (2 : ℝ) ^ (4 : ℝ) := by
          rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]; norm_num
        _ ≤ boxcarF (angQ Q y) / finZf Q := div_le_div₀ (h4lo.le.trans hF.1) hF.1 hZfpos hZf.2
    · calc
        boxcarF (angQ Q y) / finZf Q ≤ (2 : ℝ) ^ (4 : ℝ) / (2 : ℝ) ^ (-4 : ℝ) :=
          div_le_div₀ h4hi.le hF.2 h4lo hZf.1
        _ = (2 : ℝ) ^ (8 : ℝ) := by
          rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]; norm_num
  have hg_bds : ∀ u, (2 : ℝ) ^ (-8 : ℝ) ≤ fing Q u ∧ fing Q u ≤ (2 : ℝ) ^ (8 : ℝ) := fun u => by
    have hG := boxcarG_bounds (angQ Q u)
    constructor
    · calc
        (2 : ℝ) ^ (-8 : ℝ) = (2 : ℝ) ^ (-4 : ℝ) / (2 : ℝ) ^ (4 : ℝ) := by
          rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]; norm_num
        _ ≤ boxcarG (angQ Q u) / finZg Q := div_le_div₀ (h4lo.le.trans hG.1) hG.1 hZgpos hZg.2
    · calc
        boxcarG (angQ Q u) / finZg Q ≤ (2 : ℝ) ^ (4 : ℝ) / (2 : ℝ) ^ (-4 : ℝ) :=
          div_le_div₀ h4hi.le hG.2 h4lo hZg.1
        _ = (2 : ℝ) ^ (8 : ℝ) := by
          rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]; norm_num
  have hprod_bds : ∀ u, (2 : ℝ) ^ (-16 : ℝ) ≤ finf Q (x + u) * fing Q u ∧
      finf Q (x + u) * fing Q u ≤ (2 : ℝ) ^ (16 : ℝ) := fun u => by
    have h8lo : (0 : ℝ) ≤ (2 : ℝ) ^ (-8 : ℝ) := (Real.rpow_pos_of_pos (by norm_num) _).le
    have h8hi : (0 : ℝ) ≤ (2 : ℝ) ^ (8 : ℝ) := (Real.rpow_pos_of_pos (by norm_num) _).le
    constructor
    · calc
        (2 : ℝ) ^ (-16 : ℝ) = (2 : ℝ) ^ (-8 : ℝ) * (2 : ℝ) ^ (-8 : ℝ) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; norm_num
        _ ≤ finf Q (x + u) * fing Q u :=
          mul_le_mul (hf_bds _).1 (hg_bds _).1 h8lo (h8lo.trans (hf_bds _).1)
    · calc
        finf Q (x + u) * fing Q u ≤ (2 : ℝ) ^ (8 : ℝ) * (2 : ℝ) ^ (8 : ℝ) :=
          mul_le_mul (hf_bds _).2 (hg_bds _).2 (h8lo.trans (hg_bds _).1) h8hi
        _ = (2 : ℝ) ^ (16 : ℝ) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; norm_num
  have hQ_bds := avg_zmod_bounds (Q := Q) hprod_bds
  have h16lo : (0 : ℝ) < (2 : ℝ) ^ (-16 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have h16hi : (0 : ℝ) < (2 : ℝ) ^ (16 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hfinQpos : 0 < finQ Q x := lt_of_lt_of_le h16lo hQ_bds.1
  refine logb_two_abs_le_of_bounds ?_ ?_
  · calc
      (2 : ℝ) ^ (-32 : ℝ) = (2 : ℝ) ^ (-16 : ℝ) / (2 : ℝ) ^ (16 : ℝ) := by
        rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]; norm_num
      _ ≤ (finf Q (x + w) * fing Q w) / finQ Q x :=
        div_le_div₀ (h16lo.le.trans (hprod_bds w).1) (hprod_bds w).1 hfinQpos hQ_bds.2
  · calc
      (finf Q (x + w) * fing Q w) / finQ Q x ≤ (2 : ℝ) ^ (16 : ℝ) / (2 : ℝ) ^ (-16 : ℝ) :=
        div_le_div₀ h16hi.le (hprod_bds w).2 h16lo hQ_bds.1
      _ = (2 : ℝ) ^ (32 : ℝ) := by
        rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]; norm_num

private lemma abs_weighted_avg_le {p g : ZMod Q → ℝ} {B : ℝ}
    (hp : ∀ w, 0 ≤ p w) (hp_avg : (∑ w : ZMod Q, p w) / (Q : ℝ) = 1)
    (hg : ∀ w, |g w| ≤ B) :
    |(∑ w : ZMod Q, p w * g w) / (Q : ℝ)| ≤ B := by
  have hQ : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (NeZero.pos Q)
  rw [abs_div, abs_of_pos hQ]
  calc
    |∑ w : ZMod Q, p w * g w| / (Q : ℝ)
        ≤ (∑ w : ZMod Q, |p w * g w|) / (Q : ℝ) :=
          div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hQ.le
    _ ≤ (∑ w : ZMod Q, p w * B) / (Q : ℝ) := by
          refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun w _ => ?_) hQ.le
          rw [abs_mul, abs_of_nonneg (hp w)]
          exact mul_le_mul_of_nonneg_left (hg w) (hp w)
    _ = ((∑ w : ZMod Q, p w) / (Q : ℝ)) * B := by
          rw [← Finset.sum_mul, mul_div_right_comm]
    _ = B := by rw [hp_avg, one_mul]

lemma abs_finD_le (x : ZMod Q) : |finD Q x| ≤ 32 :=
  abs_weighted_avg_le Q (fun w => (finK_pos Q x w).le) (finK_avg Q x) (abs_logb_finK_le Q x)

lemma abs_finA_le (x : ZMod Q) : |finA Q x| ≤ 16 :=
  abs_weighted_avg_le Q (fun w => (finK_pos Q x w).le) (finK_avg Q x)
    (fun w => abs_logb_finfStar_le Q (x + w))

lemma abs_finE_le (x : ZMod Q) : |finE Q x| ≤ 16 :=
  abs_weighted_avg_le Q (fun w => (finK_pos Q x w).le) (finK_avg Q x)
    (fun w => abs_logb_fingStar_le Q w)

lemma finD_bounds (x : ZMod Q) : 0 ≤ finD Q x ∧ finD Q x ≤ 32 :=
  ⟨(boxcar10_finite_kl_nonneg Q x).1, (abs_le.mp (abs_finD_le Q x)).2⟩

lemma finA_bounds (x : ZMod Q) : -16 ≤ finA Q x ∧ finA Q x ≤ 16 :=
  abs_le.mp (abs_finA_le Q x)

lemma finE_bounds (x : ZMod Q) : -16 ≤ finE Q x ∧ finE Q x ≤ 16 :=
  abs_le.mp (abs_finE_le Q x)

end FiniteCircleBounds

/-! ### Part 2: Elementary Polynomial-vs-Exponential Domination -/

/-- For any exponent `K : ℕ` and rate `δ > 0`, there is an explicit constant `C > 0` such that
`(n : ℝ) ^ K ≤ C * 2 ^ (δ * n)` for ALL `n : ℕ`. -/
theorem pow_le_const_mul_two_rpow (K : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (n : ℝ) ^ K ≤ C * (2 : ℝ) ^ (δ * (n : ℝ)) := by
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set lam : ℝ := δ * Real.log 2
  have hlam : 0 < lam := mul_pos hδ hln2
  refine ⟨(K.factorial : ℝ) / lam ^ K, by positivity, fun n => ?_⟩
  have hnn : 0 ≤ lam * (n : ℝ) := mul_nonneg hlam.le (Nat.cast_nonneg n)
  have hexp : (lam * (n : ℝ)) ^ K / (K.factorial : ℝ) ≤ Real.exp (lam * (n : ℝ)) :=
    Real.pow_div_factorial_le_exp (lam * (n : ℝ)) hnn K
  have htwo : Real.exp (lam * (n : ℝ)) = (2 : ℝ) ^ (δ * (n : ℝ)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    dsimp only [lam]; ring_nf
  rw [htwo, mul_pow] at hexp
  have hfac : (0 : ℝ) < (K.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos K)
  have h1 : lam ^ K * (n : ℝ) ^ K ≤ (K.factorial : ℝ) * (2 : ℝ) ^ (δ * (n : ℝ)) := by
    have := (div_le_iff₀ hfac).mp hexp
    linarith
  have hlp : 0 < lam ^ K := pow_pos hlam K
  calc
    (n : ℝ) ^ K = (lam ^ K * (n : ℝ) ^ K) / lam ^ K := by field_simp [hlp.ne']
    _ ≤ ((K.factorial : ℝ) * (2 : ℝ) ^ (δ * (n : ℝ))) / lam ^ K :=
          div_le_div_of_nonneg_right h1 hlp.le
    _ = ((K.factorial : ℝ) / lam ^ K) * (2 : ℝ) ^ (δ * (n : ℝ)) := by ring

/-- Corollary: for any `A ≥ 0`, `K : ℕ`, `δ > 0`, and `ε > 0`, there exists `n₀` such that for all
`n ≥ n₀`, `A * (n : ℝ) ^ K * 2 ^ (-δ * n) ≤ ε`. -/
theorem poly_mul_neg_two_rpow_eventually_le (A : ℝ) (K : ℕ) {δ ε : ℝ}
    (hA : 0 ≤ A) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → A * (n : ℝ) ^ K * (2 : ℝ) ^ (-δ * (n : ℝ)) ≤ ε := by
  obtain ⟨C, hC, hpow⟩ := pow_le_const_mul_two_rpow K (half_pos hδ)
  obtain ⟨C1, hC1, hpow1⟩ := pow_le_const_mul_two_rpow 1 (half_pos hδ)
  have hbound : ∀ n : ℕ, 1 ≤ n →
      A * (n : ℝ) ^ K * (2 : ℝ) ^ (-δ * (n : ℝ)) ≤ (A * C * C1) / (n : ℝ) := fun n hn => by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have h1 := hpow n
    have h2 : (n : ℝ) ≤ C1 * (2 : ℝ) ^ ((δ / 2) * (n : ℝ)) := by simpa using hpow1 n
    have hneg : (2 : ℝ) ^ (-δ * (n : ℝ)) =
        ((2 : ℝ) ^ ((δ / 2) * (n : ℝ)))⁻¹ * ((2 : ℝ) ^ ((δ / 2) * (n : ℝ)))⁻¹ := by
      rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ ((δ / 2) * (n : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    have hinv : ((2 : ℝ) ^ ((δ / 2) * (n : ℝ)))⁻¹ ≤ C1 / (n : ℝ) := by
      rw [le_div_iff₀ hn_pos, inv_mul_le_iff₀ hpos2]
      linarith
    calc
      A * (n : ℝ) ^ K * (2 : ℝ) ^ (-δ * (n : ℝ))
          ≤ A * (C * (2 : ℝ) ^ ((δ / 2) * (n : ℝ))) * (2 : ℝ) ^ (-δ * (n : ℝ)) := by
            gcongr
      _ = A * C * ((2 : ℝ) ^ ((δ / 2) * (n : ℝ)))⁻¹ := by
            rw [hneg]; field_simp [hpos2.ne']
      _ ≤ A * C * (C1 / (n : ℝ)) := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = (A * C * C1) / (n : ℝ) := by ring
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (max 1 ((A * C * C1) / ε))
  refine ⟨n₀, fun n hn => ?_⟩
  have h1lt : (1 : ℝ) < (n : ℝ) :=
    lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hn₀ (Nat.cast_le.mpr hn))
  have h1 : 1 ≤ n := by
    have : (1 : ℕ) < n := by exact_mod_cast h1lt
    omega
  have h2 : (A * C * C1) / ε < (n : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hn₀ (Nat.cast_le.mpr hn))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hdiv : (A * C * C1) / (n : ℝ) ≤ ε := by
    rw [div_le_iff₀ hn_pos]
    have := (div_lt_iff₀ hε).mp h2
    linarith
  exact (hbound n h1).trans hdiv

/-! ### Part 3: Additive Group MitM Splittings (`ZMod P` and `ZMod M₁ × ZMod M₂`) -/

/-- MitM splitting of a finite abelian Fourier group `(G, Q)`:
for every split parameter `1 ≤ S ≤ maxS`, decomposes `G` as `hMap S h + lMap S l`
with `|splitH S| ≤ splitPoly * S`, `|splitL S| ≤ 2 * |G| / S`, and
`|splitH S| * |splitL S| ≤ 2 * |G|`. -/
structure GroupSplit (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (Q : ℕ) where
  /-- Underlying `Q`-angle Fourier group structure on `G`. -/
  FG : FourierGroup G Q
  angle_add_left : ∀ k₁ k₂ x, FG.angle (k₁ + k₂) x = FG.angle k₁ x + FG.angle k₂ x
  /-- Maximum admissible split parameter `S`. -/
  maxS : ℕ
  /-- Polynomial overhead factor on `|splitH S|`. -/
  splitPoly : ℕ
  splitPoly_pos : 0 < splitPoly
  /-- Left MitM quotient factor type at split parameter `S`. -/
  splitH : ℕ → Type
  /-- Right MitM remainder factor type at split parameter `S`. -/
  splitL : ℕ → Type
  /-- `Fintype` instance for `splitH S`. -/
  instFintypeH : ∀ S, Fintype (splitH S)
  /-- `Fintype` instance for `splitL S`. -/
  instFintypeL : ∀ S, Fintype (splitL S)
  /-- `DecidableEq` instance for `splitH S`. -/
  instDecEqH : ∀ S, DecidableEq (splitH S)
  /-- `DecidableEq` instance for `splitL S`. -/
  instDecEqL : ∀ S, DecidableEq (splitL S)
  /-- Left embedding `splitH S → G`. -/
  hMap : ∀ S, splitH S → G
  /-- Right embedding `splitL S → G`. -/
  lMap : ∀ S, splitL S → G
  /-- Canonical decomposition `G → splitH S × splitL S` for `1 ≤ S ≤ maxS`. -/
  canonRepr : ∀ (S : ℕ), 0 < S → S ≤ maxS → G → splitH S × splitL S
  canonRepr_spec : ∀ S (hS : 0 < S) (hSm : S ≤ maxS) (k : G),
    hMap S (canonRepr S hS hSm k).1 + lMap S (canonRepr S hS hSm k).2 = k
  cardH_le : ∀ S, 0 < S →
    (@Fintype.card (splitH S) (instFintypeH S) : ℝ) ≤ (splitPoly : ℝ) * (S : ℝ)
  cardL_le : ∀ S, 0 < S → S ≤ maxS →
    (@Fintype.card (splitL S) (instFintypeL S) : ℝ) ≤ 2 * (Fintype.card G : ℝ) / (S : ℝ)
  cardProd_le : ∀ S, 0 < S → S ≤ maxS →
    (@Fintype.card (splitH S) (instFintypeH S) : ℝ) *
      (@Fintype.card (splitL S) (instFintypeL S) : ℝ) ≤ 2 * (Fintype.card G : ℝ)

lemma ceil_div_mul_ge {M S : ℕ} (hS : 0 < S) : M ≤ S * ((M + S - 1) / S) := by
  have h1 := Nat.div_add_mod (M + S - 1) S
  have h2 : (M + S - 1) % S < S := Nat.mod_lt _ hS
  omega

private lemma ceil_div_le_two_div {M S : ℕ} (hS : 0 < S) (hSM : S ≤ M) :
    (((M + S - 1) / S : ℕ) : ℝ) ≤ 2 * (M : ℝ) / (S : ℝ) := by
  have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  rw [le_div_iff₀ hSpos]
  have hnat : ((M + S - 1) / S) * S ≤ 2 * M := by
    have hmul : ((M + S - 1) / S) * S ≤ M + S - 1 := by
      rw [mul_comm]; exact Nat.mul_div_le (M + S - 1) S
    omega
  exact_mod_cast hnat

/-- Instantiation 1 (Additive Subset Sum): `GroupSplit (ZMod M) M`. -/
def groupSplitZMod (M : ℕ) [NeZero M] : GroupSplit (ZMod M) M where
  FG := fourierZMod M
  angle_add_left := fourierZMod_angle_add_left M
  maxS := M
  splitPoly := 1
  splitPoly_pos := one_pos
  splitH S := Fin S
  splitL S := Fin ((M + S - 1) / S)
  instFintypeH _ := inferInstance
  instFintypeL _ := inferInstance
  instDecEqH _ := inferInstance
  instDecEqL _ := inferInstance
  hMap S h := (((h.val * ((M + S - 1) / S) : ℕ)) : ZMod M)
  lMap _ l := (l.val : ZMod M)
  canonRepr S hS hSM k :=
    let SL := (M + S - 1) / S
    have hSL : 0 < SL := Nat.div_pos (by omega) hS
    have hprod : M ≤ S * SL := ceil_div_mul_ge hS
    (⟨k.val / SL, (Nat.div_lt_iff_lt_mul hSL).mpr (lt_of_lt_of_le k.val_lt hprod)⟩,
     ⟨k.val % SL, Nat.mod_lt _ hSL⟩)
  canonRepr_spec S hS _ k := by
    dsimp only
    set SL := (M + S - 1) / S
    rw [← Nat.cast_add, mul_comm (k.val / SL) SL, Nat.div_add_mod, ZMod.natCast_zmod_val]
  cardH_le S _ := by simp
  cardL_le S hS hSM := by
    rw [Fintype.card_fin, ZMod.card]
    exact ceil_div_le_two_div hS hSM
  cardProd_le S hS hSM := by
    rw [Fintype.card_fin, Fintype.card_fin, ZMod.card]
    have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
    have h := ceil_div_le_two_div hS hSM
    have hmul := (le_div_iff₀ hSpos).mp h
    linarith

/-- Instantiation 2 (Multiplicative Exact Subset Product):
`GroupSplit (ZMod M₁ × ZMod M₂) (M₁ * M₂)`. -/
def groupSplitZModProd (M₁ M₂ : ℕ) [NeZero M₁] [NeZero M₂] :
    GroupSplit (ZMod M₁ × ZMod M₂) (M₁ * M₂) where
  FG := fourierZModProd M₁ M₂
  angle_add_left := fourierZModProd_angle_add_left M₁ M₂
  maxS := M₁
  splitPoly := M₂
  splitPoly_pos := NeZero.pos M₂
  splitH S := Fin S × ZMod M₂
  splitL S := Fin ((M₁ + S - 1) / S)
  instFintypeH _ := inferInstance
  instFintypeL _ := inferInstance
  instDecEqH _ := inferInstance
  instDecEqL _ := inferInstance
  hMap S h := ((((h.1.val * ((M₁ + S - 1) / S) : ℕ)) : ZMod M₁), h.2)
  lMap _ l := ((l.val : ZMod M₁), 0)
  canonRepr S hS hSM k :=
    let SL := (M₁ + S - 1) / S
    have hSL : 0 < SL := Nat.div_pos (by omega) hS
    have hprod : M₁ ≤ S * SL := ceil_div_mul_ge hS
    ((⟨k.1.val / SL, (Nat.div_lt_iff_lt_mul hSL).mpr (lt_of_lt_of_le k.1.val_lt hprod)⟩, k.2),
     ⟨k.1.val % SL, Nat.mod_lt _ hSL⟩)
  canonRepr_spec S hS _ k := by
    ext
    · simp only [Prod.fst_add]
      set SL := (M₁ + S - 1) / S
      rw [← Nat.cast_add, mul_comm (k.1.val / SL) SL, Nat.div_add_mod, ZMod.natCast_zmod_val]
    · simp
  cardH_le S _ := by
    rw [Fintype.card_prod, Fintype.card_fin, ZMod.card, Nat.cast_mul, mul_comm]
  cardL_le S hS hSM := by
    rw [Fintype.card_fin, Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul]
    have h1 := ceil_div_le_two_div hS hSM
    have hM2 : (1 : ℝ) ≤ (M₂ : ℝ) := by exact_mod_cast (NeZero.pos M₂)
    have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
    calc
      (((M₁ + S - 1) / S : ℕ) : ℝ) ≤ 2 * (M₁ : ℝ) / (S : ℝ) := h1
      _ ≤ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) / (S : ℝ) := by
            refine div_le_div_of_nonneg_right ?_ hSpos.le
            nlinarith [Nat.cast_nonneg (α := ℝ) M₁]
  cardProd_le S hS hSM := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_prod,
      ZMod.card, ZMod.card, Nat.cast_mul, Nat.cast_mul]
    have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
    have h := (le_div_iff₀ hSpos).mp (ceil_div_le_two_div hS hSM)
    have hM2 : (0 : ℝ) ≤ (M₂ : ℝ) := Nat.cast_nonneg M₂
    nlinarith

lemma groupSplitZMod_maxS (M : ℕ) [NeZero M] : (groupSplitZMod M).maxS = M := by rfl
lemma groupSplitZMod_splitPoly (M : ℕ) [NeZero M] : (groupSplitZMod M).splitPoly = 1 := by rfl
lemma groupSplitZModProd_maxS (M₁ M₂ : ℕ) [NeZero M₁] [NeZero M₂] :
    (groupSplitZModProd M₁ M₂).maxS = M₁ := by rfl
lemma groupSplitZModProd_splitPoly (M₁ M₂ : ℕ) [NeZero M₁] [NeZero M₂] :
    (groupSplitZModProd M₁ M₂).splitPoly = M₂ := by rfl

/-! ### Part 4: Cert B Constants, Block Partition & Pattern Quantization -/

/-- Cert B target work exponent `τ_B = 48883 / 100000`. -/
noncomputable def certBTau : ℝ := 48883 / 100000

/-- Cert B modular-group log-size `η_B = 51759 / 100000`. -/
noncomputable def certBEta : ℝ := 51759 / 100000

/-- Cert B gap `Δ_B = η_B - τ_B = 2876 / 100000`. -/
noncomputable def certBDelta : ℝ := 2876 / 100000

/-- Cert B filtering budget `2 τ_B - η_B = 46007 / 100000`. -/
noncomputable def certBVcap : ℝ := 46007 / 100000

/-- Cert B slope `a_B = Δ_B / (2 τ_B - η_B) = 2876 / 46007`. -/
noncomputable def certBA : ℝ := 2876 / 46007

/-- Cert B first moment exponent `c₁ = 834 / 100`. -/
noncomputable def certBC1 : ℝ := 834 / 100
/-- Cert B second moment exponent `c₂ = 814 / 100`. -/
noncomputable def certBC2 : ℝ := 814 / 100

/-- Cert B finite-circle moment upper bound exponent `51753 / 100000`. -/
noncomputable def certBMomUb : ℝ := 51753 / 100000

lemma certBTau_eq : certBTau = 48883 / 100000 := by rfl
lemma certBEta_eq : certBEta = 51759 / 100000 := by rfl
lemma certBDelta_eq : certBDelta = 2876 / 100000 := by rfl
lemma certBVcap_eq : certBVcap = 46007 / 100000 := by rfl
lemma certBA_eq : certBA = 2876 / 46007 := by rfl
lemma certBC1_eq : certBC1 = 834 / 100 := by rfl
lemma certBC2_eq : certBC2 = 814 / 100 := by rfl
lemma certBMomUb_eq : certBMomUb = 51753 / 100000 := by rfl

/-- Fixed number of deterministic coordinate blocks (`10^8`). -/
def chkBBlk : ℕ := 100000000

/-- Quantization & Chebyshev tolerance `ε = 10^{-7}`. -/
noncomputable def chkEps : ℝ := 1 / 10000000

/-- Number of quantized bins spanning `[-32, 32]` at resolution `chkEps`. -/
def chkGrid : ℕ := 640000002

lemma chkBBlk_eq : chkBBlk = 100000000 := by rfl
lemma chkEps_eq : chkEps = 1 / 10000000 := by rfl
lemma chkGrid_eq : chkGrid = 640000002 := by rfl

lemma chkBBlk_pos : 0 < chkBBlk := by unfold chkBBlk; norm_num
lemma chkEps_pos : 0 < chkEps := by unfold chkEps; norm_num
lemma chkGrid_pos : 0 < chkGrid := by unfold chkGrid; norm_num

instance instNeZeroChkBBlk : NeZero chkBBlk := ⟨chkBBlk_pos.ne'⟩
instance instNeZeroChkGrid : NeZero chkGrid := ⟨chkGrid_pos.ne'⟩

/-- Deterministic `r`-th coordinate block `{i : Fin n | i.val % chkBBlk = r.val}`. -/
def chkBlk (n : ℕ) (r : Fin chkBBlk) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => i.val % chkBBlk = r.val)

lemma mem_chkBlk_iff {n : ℕ} {r : Fin chkBBlk} {i : Fin n} :
    i ∈ chkBlk n r ↔ i.val % chkBBlk = r.val := by
  simp [chkBlk]

lemma chkBlk_disjoint (n : ℕ) :
    Set.PairwiseDisjoint (Finset.univ : Finset (Fin chkBBlk)) (chkBlk n) := by
  intro r₁ _ r₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro i hi₁ hi₂
  have h1 : i.val % chkBBlk = r₁.val := (Finset.mem_filter.mp hi₁).2
  have h2 : i.val % chkBBlk = r₂.val := (Finset.mem_filter.mp hi₂).2
  exact hne (Fin.ext (by omega))

lemma chkBlk_biUnion (n : ℕ) :
    (Finset.univ : Finset (Fin chkBBlk)).biUnion (chkBlk n) = Finset.univ := by
  ext i
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, chkBlk, Finset.mem_filter, iff_true]
  exact ⟨⟨i.val % chkBBlk, Nat.mod_lt _ chkBBlk_pos⟩, rfl⟩

lemma chkBlk_sum_card (n : ℕ) : ∑ r : Fin chkBBlk, (chkBlk n r).card = n := by
  have h := Finset.card_biUnion (s := (Finset.univ : Finset (Fin chkBBlk)))
    (t := chkBlk n) (chkBlk_disjoint n)
  rw [chkBlk_biUnion, Finset.card_univ, Fintype.card_fin] at h
  exact h.symm

lemma chkBlk_card_ge (n : ℕ) (r : Fin chkBBlk) : n / chkBBlk ≤ (chkBlk n r).card := by
  let f : Fin (n / chkBBlk) → Fin n := fun q =>
    ⟨q.val * chkBBlk + r.val, by
      have hq : q.val + 1 ≤ n / chkBBlk := q.isLt
      have hr : r.val < chkBBlk := r.isLt
      have hdiv : (n / chkBBlk) * chkBBlk ≤ n := by
        rw [mul_comm]; exact Nat.mul_div_le n chkBBlk
      nlinarith⟩
  have hinj : Function.Injective f := fun a b hab => by
    have hval := congrArg Fin.val hab
    dsimp only [f] at hval
    have hB : 0 < chkBBlk := chkBBlk_pos
    exact Fin.ext (by nlinarith)
  have hmem : ∀ q : Fin (n / chkBBlk), f q ∈ chkBlk n r := fun q => by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp only [f]
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
  calc
    n / chkBBlk = (Finset.univ.image f).card := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    _ ≤ (chkBlk n r).card := Finset.card_le_card (Finset.image_subset_iff.mpr fun q _ => hmem q)

lemma chkBlk_card_le (n : ℕ) (r : Fin chkBBlk) : (chkBlk n r).card ≤ n / chkBBlk + 1 := by
  let g : Fin n → Fin (n / chkBBlk + 1) := fun i =>
    ⟨i.val / chkBBlk, Nat.lt_succ_of_le (Nat.div_le_div_right i.isLt.le)⟩
  have hinj : Set.InjOn g (chkBlk n r) := fun i hi j hj hij => by
    have hdiv : i.val / chkBBlk = j.val / chkBBlk := congrArg Fin.val hij
    have hmod1 : i.val % chkBBlk = r.val := (Finset.mem_filter.mp hi).2
    have hmod2 : j.val % chkBBlk = r.val := (Finset.mem_filter.mp hj).2
    have hi_eq := Nat.div_add_mod i.val chkBBlk
    have hj_eq := Nat.div_add_mod j.val chkBBlk
    exact Fin.ext (by rw [← hi_eq, ← hj_eq, hdiv, hmod1, hmod2])
  calc
    (chkBlk n r).card = ((chkBlk n r).image g).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card (Fin (n / chkBBlk + 1)) := Finset.card_le_univ _
    _ = n / chkBBlk + 1 := Fintype.card_fin _

/-- Quantized bin index for a value `v ∈ [-32, 32]` at resolution `chkEps`. -/
noncomputable def chkQBin (v : ℝ) : Fin chkGrid :=
  ⟨min (chkGrid - 1) (Nat.floor ((v + 32) / chkEps)),
    lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt chkGrid_pos one_pos)⟩

/-- Lower endpoint of quantized bin `q : Fin chkGrid`. -/
noncomputable def chkQVal (q : Fin chkGrid) : ℝ :=
  (q.val : ℝ) * chkEps - 32

lemma chkQVal_bounds (q : Fin chkGrid) : -32 ≤ chkQVal q ∧ chkQVal q ≤ 33 := by
  unfold chkQVal chkEps
  have h1 : (0 : ℝ) ≤ (q.val : ℝ) := Nat.cast_nonneg _
  have h2 : (q.val : ℝ) < (640000002 : ℝ) := by
    have hq : q.val < 640000002 := q.isLt
    exact_mod_cast hq
  constructor <;> linarith

lemma chkQBin_approx {v : ℝ} (hlo : -32 ≤ v) (hhi : v ≤ 32) :
    chkQVal (chkQBin v) ≤ v ∧ v < chkQVal (chkQBin v) + chkEps := by
  have heps : 0 < chkEps := chkEps_pos
  have hnn : 0 ≤ (v + 32) / chkEps := div_nonneg (by linarith) heps.le
  have hub : (v + 32) / chkEps < ((chkGrid - 1 + 1 : ℕ) : ℝ) := by
    unfold chkEps chkGrid; norm_num; linarith
  have hfl_le : Nat.floor ((v + 32) / chkEps) ≤ chkGrid - 1 :=
    Nat.lt_succ_iff.mp ((Nat.floor_lt hnn).mpr hub)
  have hmin : min (chkGrid - 1) (Nat.floor ((v + 32) / chkEps)) =
      Nat.floor ((v + 32) / chkEps) := Nat.min_eq_right hfl_le
  unfold chkQVal chkQBin
  dsimp only
  rw [hmin]
  have h1 : (Nat.floor ((v + 32) / chkEps) : ℝ) ≤ (v + 32) / chkEps := Nat.floor_le hnn
  have h2 : (v + 32) / chkEps < (Nat.floor ((v + 32) / chkEps) : ℝ) + 1 := Nat.lt_floor_add_one _
  have h1' := (le_div_iff₀ heps).mp h1
  have h2' := (div_lt_iff₀ heps).mp h2
  constructor <;> linarith

/-- Fixed finite pattern space `ChkPat` (independent of `n`, `G`, `Q`, and the input instance). -/
abbrev ChkPat := Fin chkBBlk → Fin chkGrid × Fin chkGrid × Fin chkGrid

instance instNonemptyChkPat : Nonempty ChkPat :=
  ⟨fun _ => (⟨0, chkGrid_pos⟩, ⟨0, chkGrid_pos⟩, ⟨0, chkGrid_pos⟩)⟩

/-- Quantized block KL parameter `patD` extracted from pattern `π` for length `n`. -/
noncomputable def patD (n : ℕ) (π : ChkPat) (r : Fin chkBBlk) : ℝ :=
  max 0 (chkQVal (π r).1) * ((chkBlk n r).card : ℝ)

/-- Quantized block left log-density parameter `patA` from pattern `π`. -/
noncomputable def patA (n : ℕ) (π : ChkPat) (r : Fin chkBBlk) : ℝ :=
  chkQVal (π r).2.1 * ((chkBlk n r).card : ℝ)

/-- Quantized block right log-density parameter `patE` from pattern `π`. -/
noncomputable def patE (n : ℕ) (π : ChkPat) (r : Fin chkBBlk) : ℝ :=
  chkQVal (π r).2.2 * ((chkBlk n r).card : ℝ)

/-- Quantized block left shift exponent `patAlpha = max 0 (patD - patA)`. -/
noncomputable def patAlpha (n : ℕ) (π : ChkPat) (r : Fin chkBBlk) : ℝ :=
  max 0 (patD n π r - patA n π r)

/-- Quantized block right shift exponent `patGamma = max 0 (patD - patE)`. -/
noncomputable def patGamma (n : ℕ) (π : ChkPat) (r : Fin chkBBlk) : ℝ :=
  max 0 (patD n π r - patE n π r)

/-- Quantized block filtering gain `patU = patA + patE - patD`. -/
noncomputable def patU (n : ℕ) (π : ChkPat) (r : Fin chkBBlk) : ℝ :=
  patA n π r + patE n π r - patD n π r

/-- Quantized block filtering cost `patV = patAlpha + patGamma`. -/
noncomputable def patV (n : ℕ) (π : ChkPat) (r : Fin chkBBlk) : ℝ :=
  patAlpha n π r + patGamma n π r

lemma patD_bounds (n : ℕ) (π : ChkPat) (r : Fin chkBBlk) :
    0 ≤ patD n π r ∧ patD n π r ≤ 33 * ((chkBlk n r).card : ℝ) := by
  unfold patD
  have hq := chkQVal_bounds (π r).1
  have hm : (0 : ℝ) ≤ ((chkBlk n r).card : ℝ) := Nat.cast_nonneg _
  constructor
  · exact mul_nonneg (le_max_left _ _) hm
  · exact mul_le_mul_of_nonneg_right (max_le (by norm_num) hq.2) hm

lemma patU_le (n : ℕ) (π : ChkPat) (r : Fin chkBBlk) :
    patU n π r ≤ 66 * ((chkBlk n r).card : ℝ) := by
  unfold patU patA patE patD
  have ha := (chkQVal_bounds (π r).2.1).2
  have he := (chkQVal_bounds (π r).2.2).2
  have hd : 0 ≤ max 0 (chkQVal (π r).1) := le_max_left _ _
  have hm : (0 : ℝ) ≤ ((chkBlk n r).card : ℝ) := Nat.cast_nonneg _
  nlinarith

lemma patV_nonneg (n : ℕ) (π : ChkPat) (r : Fin chkBBlk) : 0 ≤ patV n π r :=
  add_nonneg (le_max_left _ _) (le_max_left _ _)

lemma patAlpha_nonneg (n : ℕ) (π : ChkPat) (r : Fin chkBBlk) : 0 ≤ patAlpha n π r :=
  le_max_left _ _

lemma patGamma_nonneg (n : ℕ) (π : ChkPat) (r : Fin chkBBlk) : 0 ≤ patGamma n π r :=
  le_max_left _ _

lemma patAlpha_ge_sub (n : ℕ) (π : ChkPat) (r : Fin chkBBlk) :
    patD n π r - patA n π r ≤ patAlpha n π r := le_max_right _ _

lemma patGamma_ge_sub (n : ℕ) (π : ChkPat) (r : Fin chkBBlk) :
    patD n π r - patE n π r ≤ patGamma n π r := le_max_right _ _

lemma patU_eq (n : ℕ) (π : ChkPat) (r : Fin chkBBlk) :
    patU n π r = patA n π r + patE n π r - patD n π r := by rfl

lemma patV_eq (n : ℕ) (π : ChkPat) (r : Fin chkBBlk) :
    patV n π r = patAlpha n π r + patGamma n π r := by rfl

/-- Pattern classification `patternOf` of an angle vector `x : Fin n → ZMod Q`. -/
noncomputable def patternOf {Q n : ℕ} [NeZero Q] (x : Fin n → ZMod Q) : ChkPat :=
  fun r =>
    let m : ℝ := ((chkBlk n r).card : ℝ)
    (chkQBin ((∑ i ∈ chkBlk n r, finD Q (x i)) / m),
     chkQBin ((∑ i ∈ chkBlk n r, finA Q (x i)) / m),
     chkQBin ((∑ i ∈ chkBlk n r, finE Q (x i)) / m))

/-- Exact block approximation inequalities whenever `patternOf x = π` and every block is nonempty
(`chkBBlk ≤ n`). -/
theorem patternOf_approx {Q n : ℕ} [NeZero Q] (hn : chkBBlk ≤ n)
    (x : Fin n → ZMod Q) {π : ChkPat} (hπ : patternOf x = π) (r : Fin chkBBlk) :
    let m : ℝ := ((chkBlk n r).card : ℝ)
    let D_r := ∑ i ∈ chkBlk n r, finD Q (x i)
    let A_r := ∑ i ∈ chkBlk n r, finA Q (x i)
    let E_r := ∑ i ∈ chkBlk n r, finE Q (x i)
    patD n π r ≤ D_r ∧ D_r ≤ patD n π r + chkEps * m ∧
    patA n π r ≤ A_r ∧ A_r ≤ patA n π r + chkEps * m ∧
    patE n π r ≤ E_r ∧ E_r ≤ patE n π r + chkEps * m ∧
    |patU n π r - ∑ i ∈ chkBlk n r, finU Q (x i)| ≤ 3 * chkEps * m ∧
    |patV n π r - ∑ i ∈ chkBlk n r, finV Q (x i)| ≤ 2 * chkEps * m := by
  intro m D_r A_r E_r
  have hm_pos : 0 < m := by
    have hge : 1 ≤ n / chkBBlk := Nat.div_pos hn chkBBlk_pos
    have hcard : 0 < (chkBlk n r).card := lt_of_lt_of_le one_pos (hge.trans (chkBlk_card_ge n r))
    exact Nat.cast_pos.mpr hcard
  have hD_avg : 0 ≤ D_r / m ∧ D_r / m ≤ 32 := by
    constructor
    · exact div_nonneg (Finset.sum_nonneg fun i _ => (finD_bounds Q (x i)).1) hm_pos.le
    · rw [div_le_iff₀ hm_pos]
      calc
        D_r ≤ ∑ _i ∈ chkBlk n r, (32 : ℝ) := Finset.sum_le_sum fun i _ => (finD_bounds Q (x i)).2
        _ = 32 * m := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hA_avg : -32 ≤ A_r / m ∧ A_r / m ≤ 32 := by
    constructor
    · rw [le_div_iff₀ hm_pos]
      calc
        -32 * m = ∑ _i ∈ chkBlk n r, (-32 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ A_r := Finset.sum_le_sum fun i _ => by linarith [(finA_bounds Q (x i)).1]
    · rw [div_le_iff₀ hm_pos]
      calc
        A_r ≤ ∑ _i ∈ chkBlk n r, (32 : ℝ) :=
          Finset.sum_le_sum fun i _ => by linarith [(finA_bounds Q (x i)).2]
        _ = 32 * m := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hE_avg : -32 ≤ E_r / m ∧ E_r / m ≤ 32 := by
    constructor
    · rw [le_div_iff₀ hm_pos]
      calc
        -32 * m = ∑ _i ∈ chkBlk n r, (-32 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ E_r := Finset.sum_le_sum fun i _ => by linarith [(finE_bounds Q (x i)).1]
    · rw [div_le_iff₀ hm_pos]
      calc
        E_r ≤ ∑ _i ∈ chkBlk n r, (32 : ℝ) :=
          Finset.sum_le_sum fun i _ => by linarith [(finE_bounds Q (x i)).2]
        _ = 32 * m := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hD_q := chkQBin_approx (by linarith [hD_avg.1]) hD_avg.2
  have hA_q := chkQBin_approx hA_avg.1 hA_avg.2
  have hE_q := chkQBin_approx hE_avg.1 hE_avg.2
  have hπr : π r = (chkQBin (D_r / m), chkQBin (A_r / m), chkQBin (E_r / m)) := by
    rw [← hπ]; rfl
  have hD_bounds : patD n π r ≤ D_r ∧ D_r ≤ patD n π r + chkEps * m := by
    unfold patD
    rw [hπr]
    dsimp only
    have h1 : max 0 (chkQVal (chkQBin (D_r / m))) ≤ D_r / m := max_le hD_avg.1 hD_q.1
    have h2 : D_r / m ≤ max 0 (chkQVal (chkQBin (D_r / m))) + chkEps := by
      linarith [le_max_right (0 : ℝ) (chkQVal (chkQBin (D_r / m))), hD_q.2]
    have h1' := (le_div_iff₀ hm_pos).mp h1
    have h2' := (div_le_iff₀ hm_pos).mp h2
    constructor <;> linarith
  have hA_bounds : patA n π r ≤ A_r ∧ A_r ≤ patA n π r + chkEps * m := by
    unfold patA
    rw [hπr]
    dsimp only
    have h1' := (le_div_iff₀ hm_pos).mp hA_q.1
    have h2' := (div_le_iff₀ hm_pos).mp hA_q.2.le
    constructor <;> linarith
  have hE_bounds : patE n π r ≤ E_r ∧ E_r ≤ patE n π r + chkEps * m := by
    unfold patE
    rw [hπr]
    dsimp only
    have h1' := (le_div_iff₀ hm_pos).mp hE_q.1
    have h2' := (div_le_iff₀ hm_pos).mp hE_q.2.le
    constructor <;> linarith
  have hU_eq : ∑ i ∈ chkBlk n r, finU Q (x i) = A_r + E_r - D_r := by
    simp only [finU, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rfl
  have hV_eq : ∑ i ∈ chkBlk n r, finV Q (x i) = (D_r - A_r) + (D_r - E_r) := by
    have hpt : ∀ i, finV Q (x i) = (finD Q (x i) - finA Q (x i)) +
        (finD Q (x i) - finE Q (x i)) := fun i => by unfold finV; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rfl
  have hDA_nn : 0 ≤ D_r - A_r := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_nonneg fun i _ => (boxcar10_finite_kl_nonneg Q (x i)).2.1
  have hDE_nn : 0 ≤ D_r - E_r := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_nonneg fun i _ => (boxcar10_finite_kl_nonneg Q (x i)).2.2.1
  have halpha_err : |patAlpha n π r - (D_r - A_r)| ≤ chkEps * m := by
    unfold patAlpha
    rw [abs_le]
    constructor
    · have : patD n π r - patA n π r ≤ max 0 (patD n π r - patA n π r) := le_max_right _ _
      linarith
    · have : max 0 (patD n π r - patA n π r) ≤ (D_r - A_r) + chkEps * m :=
        max_le (by linarith [chkEps_pos]) (by linarith)
      linarith
  have hgamma_err : |patGamma n π r - (D_r - E_r)| ≤ chkEps * m := by
    unfold patGamma
    rw [abs_le]
    constructor
    · have : patD n π r - patE n π r ≤ max 0 (patD n π r - patE n π r) := le_max_right _ _
      linarith
    · have : max 0 (patD n π r - patE n π r) ≤ (D_r - E_r) + chkEps * m :=
        max_le (by linarith [chkEps_pos]) (by linarith)
      linarith
  have hU_err : |patU n π r - ∑ i ∈ chkBlk n r, finU Q (x i)| ≤ 3 * chkEps * m := by
    rw [hU_eq, abs_le]
    unfold patU
    constructor <;> linarith
  have hV_err : |patV n π r - ∑ i ∈ chkBlk n r, finV Q (x i)| ≤ 2 * chkEps * m := by
    rw [hV_eq]
    unfold patV
    have h1 := abs_le.mp halpha_err
    have h2 := abs_le.mp hgamma_err
    rw [abs_le]
    constructor <;> linarith
  exact ⟨hD_bounds.1, hD_bounds.2, hA_bounds.1, hA_bounds.2, hE_bounds.1, hE_bounds.2,
    hU_err, hV_err⟩

/-! ### Part 5: Greedy Fractional-Knapsack Block Selection & Two-Regime Dichotomy -/

/-- Simple insertion sort helper for greedy ratio ordering. -/
def insInsert {α : Type*} (le : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if le x y then x :: y :: ys else y :: insInsert le x ys

/-- Simple insertion sort for greedy fractional-knapsack ratio ordering. -/
def insSort {α : Type*} (le : α → α → Bool) : List α → List α
  | [] => []
  | x :: xs => insInsert le x (insSort le xs)

lemma insInsert_perm {α : Type*} (le : α → α → Bool) (x : α) (l : List α) :
    (insInsert le x l).Perm (x :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    unfold insInsert
    split_ifs
    · exact List.Perm.refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

lemma insSort_perm {α : Type*} (le : α → α → Bool) (l : List α) :
    (insSort le l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    exact (insInsert_perm le x (insSort le xs)).trans (List.Perm.cons x ih)

lemma insInsert_pairwise {α : Type*} {le : α → α → Bool} {P : α → Prop}
    (htot : ∀ a b, P a → P b → le a b = true ∨ le b a = true)
    (htrans : ∀ a b c, P a → P b → P c → le a b = true → le b c = true → le a c = true)
    {x : α} (hx : P x) {l : List α} (hl : ∀ y ∈ l, P y)
    (hpw : l.Pairwise (fun a b => le a b = true)) :
    (insInsert le x l).Pairwise (fun a b => le a b = true) := by
  induction l with
  | nil => simp [insInsert]
  | cons y ys ih =>
    unfold insInsert
    have hy : P y := hl y (List.mem_cons_self ..)
    have hys : ∀ z ∈ ys, P z := fun z hz => hl z (List.mem_cons_of_mem y hz)
    rcases List.pairwise_cons.mp hpw with ⟨hy_rel, hys_pw⟩
    split_ifs with hxy
    · refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨hy_rel, hys_pw⟩⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hzy
      · exact hxy
      · exact htrans x y z hx hy (hys z hzy) hxy (hy_rel z hzy)
    · have hyx : le y x = true := (htot x y hx hy).resolve_left (by simpa using hxy)
      refine List.pairwise_cons.mpr ⟨?_, ih hys hys_pw⟩
      intro z hz
      have hz' : z ∈ x :: ys := (insInsert_perm le x ys).subset hz
      rcases List.mem_cons.mp hz' with rfl | hzy
      · exact hyx
      · exact hy_rel z hzy

lemma insSort_pairwise {α : Type*} {le : α → α → Bool} {P : α → Prop}
    (htot : ∀ a b, P a → P b → le a b = true ∨ le b a = true)
    (htrans : ∀ a b c, P a → P b → P c → le a b = true → le b c = true → le a c = true)
    {l : List α} (hl : ∀ y ∈ l, P y) :
    (insSort le l).Pairwise (fun a b => le a b = true) := by
  induction l with
  | nil => simp [insSort]
  | cons x xs ih =>
    have hx : P x := hl x (List.mem_cons_self ..)
    have hxs : ∀ y ∈ xs, P y := fun y hy => hl y (List.mem_cons_of_mem x hy)
    have hmem : ∀ y ∈ insSort le xs, P y := fun y hy => hxs y ((insSort_perm le xs).subset hy)
    exact insInsert_pairwise htot htrans hx hmem (ih hxs)

/-- Greedy prefix taking elements while cumulative `v` stays `≤ rem`. -/
noncomputable def takePrefix {α : Type*} (v : α → ℝ) : ℝ → List α → List α
  | _, [] => []
  | rem, x :: xs =>
    letI := Classical.propDecidable (v x ≤ rem)
    if v x ≤ rem then x :: takePrefix v (rem - v x) xs else []

lemma takePrefix_spec {α : Type*} (v : α → ℝ) :
    ∀ (l : List α) (rem : ℝ), 0 ≤ rem →
      ((takePrefix v rem l).map v).sum ≤ rem ∧
      (takePrefix v rem l = l ∨
        ∃ rStar rest, l = takePrefix v rem l ++ rStar :: rest ∧
          rem < ((takePrefix v rem l).map v).sum + v rStar) := by
  intro l
  induction l with
  | nil =>
    intro rem hrem
    simp [takePrefix, hrem]
  | cons x xs ih =>
    intro rem hrem
    unfold takePrefix
    split_ifs with hx
    · have hrem' : 0 ≤ rem - v x := by linarith
      obtain ⟨hsum, hcase⟩ := ih (rem - v x) hrem'
      refine ⟨by simp; linarith, ?_⟩
      rcases hcase with hall | ⟨rStar, rest, hsplit, hgt⟩
      · left; simp [hall]
      · right
        refine ⟨rStar, rest, by rw [List.cons_append, ← hsplit], by simp; linarith⟩
    · refine ⟨by simp [hrem], Or.inr ⟨x, xs, rfl, by simp; linarith⟩⟩

/-- Greedy active-block list for `(u, v)` under budget `B_v`:
filters blocks with `u r > 0`, sorts by descending ratio `u r / v r` (`v r₁ * u r₂ ≤ v r₂ * u r₁`),
and takes the longest prefix of total `v`-weight `≤ B_v`. -/
noncomputable def selectBlocksList (u v : Fin chkBBlk → ℝ) (Bv : ℝ) : List (Fin chkBBlk) :=
  letI : ∀ r, Decidable (0 < u r) := fun _ => Classical.propDecidable _
  letI : ∀ a b, Decidable (v a * u b ≤ v b * u a) := fun _ _ => Classical.propDecidable _
  let posList := (List.finRange chkBBlk).filter (fun r => decide (0 < u r))
  let sorted := insSort (fun a b => decide (v a * u b ≤ v b * u a)) posList
  takePrefix v Bv sorted

/-- Active block `Finset` returned by greedy selection. -/
noncomputable def selectBlocks (u v : Fin chkBBlk → ℝ) (Bv : ℝ) : Finset (Fin chkBBlk) :=
  (selectBlocksList u v Bv).toFinset

/-- **Greedy Fractional-Knapsack Dichotomy (Two-Regime Domination):**
for any `u, v : Fin chkBBlk → ℝ` with `∀ r, 0 ≤ v r`, `∀ r, u r ≤ uMax`, and budget `Bv > 0`:
1. `∑ r ∈ selectBlocks u v Bv, v r ≤ Bv`;
2. Either ALL positive-`u` blocks fit (`∑ r ∈ selectBlocks u v Bv, u r ≥ ∑ r, u r`), OR there is
   a cutoff block `rStar` with `0 < u rStar ≤ uMax`, `V_sel > Bv`, and
   `∑ r, u r ≤ ((∑ r ∈ selectBlocks u v Bv, u r) + u rStar) / Bv * (∑ r, v r)`! -/
theorem selectBlocks_dichotomy (u v : Fin chkBBlk → ℝ) {Bv : ℝ}
    (hv : ∀ r, 0 ≤ v r) (hBv : 0 < Bv) :
    (∑ r ∈ selectBlocks u v Bv, v r ≤ Bv) ∧
    ((∑ r : Fin chkBBlk, u r ≤ ∑ r ∈ selectBlocks u v Bv, u r) ∨
      ∃ rStar : Fin chkBBlk, 0 < u rStar ∧
        Bv < ∑ r : Fin chkBBlk, v r ∧
        ∑ r : Fin chkBBlk, u r ≤
          (((∑ r ∈ selectBlocks u v Bv, u r) + u rStar) / Bv) * (∑ r : Fin chkBBlk, v r)) := by
  classical
  let le : Fin chkBBlk → Fin chkBBlk → Bool := fun a b =>
    @decide (v a * u b ≤ v b * u a) (Classical.propDecidable _)
  let posList := (List.finRange chkBBlk).filter
    (fun r => @decide (0 < u r) (Classical.propDecidable _))
  let sorted := insSort le posList
  have hsel_eq : selectBlocksList u v Bv = takePrefix v Bv sorted := rfl
  have hpos_nodup : posList.Nodup := (List.nodup_finRange chkBBlk).filter _
  have hsorted_perm : sorted.Perm posList := insSort_perm le posList
  have hsorted_nodup : sorted.Nodup := hsorted_perm.nodup_iff.mpr hpos_nodup
  have hpos_mem : ∀ r ∈ posList, 0 < u r := fun r hr => by
    have := (List.mem_filter.mp hr).2
    simpa using this
  have hsorted_pos : ∀ r ∈ sorted, 0 < u r := fun r hr => hpos_mem r (hsorted_perm.subset hr)
  have htot : ∀ a b, 0 < u a → 0 < u b → le a b = true ∨ le b a = true := fun a b _ _ => by
    simp only [le, decide_eq_true_eq]
    exact le_total (v a * u b) (v b * u a)
  have htrans : ∀ a b c, 0 < u a → 0 < u b → 0 < u c →
      le a b = true → le b c = true → le a c = true := fun a b c ha hb hc hab hbc => by
    simp only [le, decide_eq_true_eq] at hab hbc ⊢
    have h1 : v a * u b * u c ≤ v b * u a * u c := mul_le_mul_of_nonneg_right hab hc.le
    have h2 : v b * u c * u a ≤ v c * u b * u a := mul_le_mul_of_nonneg_right hbc ha.le
    have h3 : (v a * u c) * u b ≤ (v c * u a) * u b := by linarith
    exact le_of_mul_le_mul_right h3 hb
  have hpw : sorted.Pairwise (fun a b => le a b = true) :=
    insSort_pairwise htot htrans hpos_mem
  obtain ⟨hsum_le, hcase⟩ := takePrefix_spec v sorted Bv hBv.le
  set pref := takePrefix v Bv sorted
  have hpref_nodup : pref.Nodup := by
    rcases hcase with hall | ⟨rStar, rest, hsplit, _⟩
    · rw [hall]; exact hsorted_nodup
    · rw [hsplit] at hsorted_nodup
      exact (List.nodup_append.mp hsorted_nodup).1
  have hsum_v : ∑ r ∈ selectBlocks u v Bv, v r = (pref.map v).sum := by
    unfold selectBlocks
    rw [hsel_eq]
    exact List.sum_toFinset v hpref_nodup
  have hsum_u : ∑ r ∈ selectBlocks u v Bv, u r = (pref.map u).sum := by
    unfold selectBlocks
    rw [hsel_eq]
    exact List.sum_toFinset u hpref_nodup
  refine ⟨hsum_v ▸ hsum_le, ?_⟩
  rcases hcase with hall | ⟨rStar, rest, hsplit, hgt⟩
  · -- Case 1: All positive-`u` blocks fit!
    left
    have hsub : ∀ r : Fin chkBBlk, 0 < u r → r ∈ selectBlocks u v Bv := fun r hr => by
      unfold selectBlocks
      rw [hsel_eq, hall, List.mem_toFinset]
      refine hsorted_perm.symm.subset (List.mem_filter.mpr ⟨List.mem_finRange r, ?_⟩)
      simpa using hr
    have hsum_split : ∑ r : Fin chkBBlk, u r =
        (∑ r ∈ selectBlocks u v Bv, u r) +
          ∑ r ∈ Finset.univ \ selectBlocks u v Bv, u r := by
      rw [← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.subset_univ _)]
    have hnp : ∑ r ∈ Finset.univ \ selectBlocks u v Bv, u r ≤ 0 :=
      Finset.sum_nonpos fun r hr => by
        have hnot : r ∉ selectBlocks u v Bv := (Finset.mem_sdiff.mp hr).2
        exact le_of_not_gt fun hpos => hnot (hsub r hpos)
    linarith
  · -- Case 2: Cutoff block `rStar` did not fit (`Bv < V_sel`).
    right
    have hrStar_mem : rStar ∈ sorted := by rw [hsplit]; simp
    have hrStar_u : 0 < u rStar := hsorted_pos rStar hrStar_mem
    have hVsel_gt : Bv < (∑ r ∈ selectBlocks u v Bv, v r) + v rStar := by
      rw [hsum_v]; exact hgt
    have hvStar_pos : 0 < v rStar := by linarith [hsum_le, hgt]
    set lam : ℝ := u rStar / v rStar
    have hlam_pos : 0 < lam := div_pos hrStar_u hvStar_pos
    rw [hsplit] at hpw
    have hpw_app := List.pairwise_append.mp hpw
    have hpref_ge : ∀ r ∈ pref, lam * v r ≤ u r := fun r hr => by
      have hrel : le r rStar = true := hpw_app.2.2 r hr rStar (List.mem_cons_self ..)
      simp only [le, decide_eq_true_eq] at hrel
      dsimp only [lam]
      rw [div_mul_eq_mul_div, div_le_iff₀ hvStar_pos]
      linarith
    have hrest_le : ∀ r ∈ rest, u r ≤ lam * v r := fun r hr => by
      have hrel : le rStar r = true := (List.pairwise_cons.mp hpw_app.2.1).1 r hr
      simp only [le, decide_eq_true_eq] at hrel
      dsimp only [lam]
      rw [div_mul_eq_mul_div, le_div_iff₀ hvStar_pos]
      linarith
    set S_sel : Finset (Fin chkBBlk) := insert rStar (selectBlocks u v Bv)
    have hrStar_not : rStar ∉ selectBlocks u v Bv := by
      unfold selectBlocks
      rw [hsel_eq, List.mem_toFinset]
      rw [hsplit] at hsorted_nodup
      exact fun h =>
        (List.nodup_append.mp hsorted_nodup).2.2 rStar h rStar (List.mem_cons_self ..) rfl
    have hUsel_eq : ∑ r ∈ S_sel, u r = (∑ r ∈ selectBlocks u v Bv, u r) + u rStar := by
      rw [Finset.sum_insert hrStar_not, add_comm]
    have hVsel_eq : ∑ r ∈ S_sel, v r = (∑ r ∈ selectBlocks u v Bv, v r) + v rStar := by
      rw [Finset.sum_insert hrStar_not, add_comm]
    have hUsel_ge : lam * (∑ r ∈ S_sel, v r) ≤ ∑ r ∈ S_sel, u r := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun r hr => ?_
      rcases Finset.mem_insert.mp hr with rfl | hmem
      · dsimp only [lam]; field_simp [hvStar_pos.ne']; rfl
      · unfold selectBlocks at hmem
        rw [hsel_eq, List.mem_toFinset] at hmem
        exact hpref_ge r hmem
    have hout_le : ∀ r ∈ Finset.univ \ S_sel, u r ≤ lam * v r := fun r hr => by
      have hnot : r ∉ S_sel := (Finset.mem_sdiff.mp hr).2
      by_cases hpos : 0 < u r
      · have hmem_s : r ∈ sorted := hsorted_perm.symm.subset
          (List.mem_filter.mpr ⟨List.mem_finRange r, by simpa using hpos⟩)
        rw [hsplit, List.mem_append, List.mem_cons] at hmem_s
        rcases hmem_s with hp | rfl | hre
        · exfalso
          exact hnot (Finset.mem_insert_of_mem
            (by unfold selectBlocks; rw [hsel_eq]; exact List.mem_toFinset.mpr hp))
        · exfalso; exact hnot (Finset.mem_insert_self ..)
        · exact hrest_le r hre
      · exact (le_of_not_gt hpos).trans (mul_nonneg hlam_pos.le (hv r))
    set U_sel := ∑ r ∈ S_sel, u r
    set V_sel := ∑ r ∈ S_sel, v r
    set U_tot := ∑ r : Fin chkBBlk, u r
    set V_tot := ∑ r : Fin chkBBlk, v r
    have hVsel_pos : 0 < V_sel := lt_trans hBv (hVsel_eq ▸ hVsel_gt)
    have hUsel_pos : 0 < U_sel := lt_of_lt_of_le (mul_pos hlam_pos hVsel_pos) hUsel_ge
    have hU_split : U_tot = U_sel + ∑ r ∈ Finset.univ \ S_sel, u r := by
      rw [← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.subset_univ _)]
    have hV_split : V_tot = V_sel + ∑ r ∈ Finset.univ \ S_sel, v r := by
      rw [← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.subset_univ _)]
    have hrem_nn : 0 ≤ ∑ r ∈ Finset.univ \ S_sel, v r := Finset.sum_nonneg fun r _ => hv r
    have hVtot_ge : V_sel ≤ V_tot := by linarith
    have hU_le_lam : U_tot - U_sel ≤ lam * (V_tot - V_sel) := by
      rw [hU_split, hV_split, add_sub_cancel_left, add_sub_cancel_left, Finset.mul_sum]
      exact Finset.sum_le_sum hout_le
    have hlam_le : lam ≤ U_sel / V_sel := (le_div_iff₀ hVsel_pos).mpr hUsel_ge
    have hU_ratio : U_tot ≤ (U_sel / V_sel) * V_tot := by
      have h1 : lam * (V_tot - V_sel) ≤ (U_sel / V_sel) * (V_tot - V_sel) :=
        mul_le_mul_of_nonneg_right hlam_le (by linarith)
      have h2 : U_sel + (U_sel / V_sel) * (V_tot - V_sel) = (U_sel / V_sel) * V_tot := by
        field_simp [hVsel_pos.ne']; ring
      linarith
    have hdiv_le : U_sel / V_sel ≤ U_sel / Bv :=
      div_le_div_of_nonneg_left hUsel_pos.le hBv (hVsel_eq ▸ hVsel_gt).le
    have hVtot_nn : 0 ≤ V_tot := Finset.sum_nonneg fun r _ => hv r
    refine ⟨rStar, hrStar_u, lt_of_lt_of_le (hVsel_eq ▸ hVsel_gt) hVtot_ge, ?_⟩
    rw [← hUsel_eq]
    exact hU_ratio.trans (mul_le_mul_of_nonneg_right hdiv_le hVtot_nn)

end Papers.subset_sum_product_0488
