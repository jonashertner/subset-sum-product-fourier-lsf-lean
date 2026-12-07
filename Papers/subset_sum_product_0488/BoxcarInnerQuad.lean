module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Papers.subset_sum_product_0488.BoxcarBase

/-!
# Boxcar-10 Inner Quadrature Errors and MVT Propagation

Proves Appendix A.3 inner trapezoid quadrature errors and mean-value-theorem propagation bounds
for `boxcarZf`, `boxcarZg`, `boxcarZfk`, `boxcarZgk`, `boxcarP`, `boxcarY`, `boxcarL`, `boxcarB`,
`boxcarU`, and `boxcarV`.
-/

@[expose] public section

namespace Papers.subset_sum_product_0488

open scoped BigOperators

/-! ### Part 3: Appendix A.3 Inner Quadrature Errors & MVT Propagation -/

/-- Elementary MVT bound for `log_2`: for `0 < m <= a, b`, `|logb 2 a - logb 2 b| <= |a - b| / (m *
log 2)`. -/
lemma abs_logb_sub_le {m a b : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) :
    |Real.logb 2 a - Real.logb 2 b| ≤ |a - b| / (m * Real.log 2) := by
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.logb, Real.logb, ← sub_div, abs_div, abs_of_pos hln2, ← div_div]
  refine div_le_div_of_nonneg_right ?_ hln2.le
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Real.log) (f' := fun t : ℝ => t⁻¹) (s := Set.Ici m) (C := m⁻¹)
    (fun t ht => (Real.hasDerivAt_log (lt_of_lt_of_le hm ht).ne').hasDerivWithinAt)
    (fun t ht => by
      have htpos : 0 < t := lt_of_lt_of_le hm ht
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr htpos)]
      exact inv_anti₀ hm ht)
    (convex_Ici m) hb ha
  simpa [Real.norm_eq_abs, div_eq_inv_mul] using hmv

lemma norm_boxcarR_C_strip {σ : ℝ} (z : ℂ) (hz : z ∈ closedStrip σ) :
    ‖boxcarRC z‖ ≤ ∑ j : Fin 10, (|(boxcarRCoeff j.1 : ℝ)| / 1000) *
      Real.cosh (((j.1 + 1 : ℕ) : ℝ) * σ) := by
  unfold boxcarRC
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, norm_div, Complex.norm_intCast, Complex.norm_ofNat]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simpa using norm_cos_mul_le_cosh (j.1 + 1) z hz

lemma norm_boxcarS_C_strip {σ : ℝ} (z : ℂ) (hz : z ∈ closedStrip σ) :
    ‖boxcarSC z‖ ≤ ∑ j : Fin 10, (|(boxcarSCoeff j.1 : ℝ)| / 1000) *
      Real.cosh (((j.1 + 1 : ℕ) : ℝ) * σ) := by
  unfold boxcarSC
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, norm_div, Complex.norm_intCast, Complex.norm_ofNat]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simpa using norm_cos_mul_le_cosh (j.1 + 1) z hz

lemma norm_boxcarRbeta_C_strip {β σ : ℝ} (z : ℂ) (hz : z ∈ closedStrip σ) :
    ‖boxcarRbetaC β z‖ ≤ ∑ j : Fin 10, (|(boxcarRCoeff j.1 : ℝ)| / 1000) *
      Real.cosh (((j.1 + 1 : ℕ) : ℝ) * β) * Real.cosh (((j.1 + 1 : ℕ) : ℝ) * σ) := by
  unfold boxcarRbetaC
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, norm_mul, norm_div, Complex.norm_intCast, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simpa using norm_cos_mul_le_cosh (j.1 + 1) z hz

lemma norm_boxcarSbeta_C_strip {β σ : ℝ} (z : ℂ) (hz : z ∈ closedStrip σ) :
    ‖boxcarSbetaC β z‖ ≤ ∑ j : Fin 10, (|(boxcarSCoeff j.1 : ℝ)| / 1000) *
      Real.cosh (((j.1 + 1 : ℕ) : ℝ) * β) * Real.cosh (((j.1 + 1 : ℕ) : ℝ) * σ) := by
  unfold boxcarSbetaC
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, norm_mul, norm_div, Complex.norm_intCast, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simpa using norm_cos_mul_le_cosh (j.1 + 1) z hz

lemma norm_cexp_log2_le {w : ℂ} {B : ℝ} (h : ‖w‖ ≤ B) :
    ‖Complex.exp (w * (Real.log 2 : ℂ))‖ ≤ (2 : ℝ) ^ B := by
  rw [Complex.norm_exp, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine Real.exp_le_exp.mpr ?_
  have hre : (w * (Real.log 2 : ℂ)).re = w.re * Real.log 2 := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [hre, mul_comm (Real.log 2) B]
  exact mul_le_mul_of_nonneg_right ((Complex.re_le_norm w).trans h) (Real.log_pos (by norm_num)).le

lemma dRIn_mem : dRIn.Mem (∑ j : Fin 10, (|(boxcarRCoeff j.1 : ℝ)| / 1000) *
    Real.cosh (((j.1 + 1 : ℕ) : ℝ) * (35 / 100 : ℝ))) := by
  unfold dRIn
  have hsum : (∑ j : Fin 10, (|(boxcarRCoeff j.1 : ℝ)| / 1000) *
        Real.cosh (((j.1 + 1 : ℕ) : ℝ) * (35 / 100 : ℝ))) =
      (∑ j : Fin 10, ((|boxcarRCoeff j.1| : ℤ) : ℝ) *
        Real.cosh (((j.1 + 1 : ℕ) : ℝ) * (35 / 100 : ℝ))) / ((1000 : ℕ) : ℝ) := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => ?_
    simp [Int.cast_abs, div_mul_eq_mul_div]
  rw [hsum]
  exact dDivNat_mem (n := 1000) (dFoldAdd_mem fun j =>
    dScaleInt_mem |boxcarRCoeff j.1| (coshJsFn_mem j)) (by norm_num)

lemma dSIn_mem : dSIn.Mem (∑ j : Fin 10, (|(boxcarSCoeff j.1 : ℝ)| / 1000) *
    Real.cosh (((j.1 + 1 : ℕ) : ℝ) * (35 / 100 : ℝ))) := by
  unfold dSIn
  have hsum : (∑ j : Fin 10, (|(boxcarSCoeff j.1 : ℝ)| / 1000) *
        Real.cosh (((j.1 + 1 : ℕ) : ℝ) * (35 / 100 : ℝ))) =
      (∑ j : Fin 10, ((|boxcarSCoeff j.1| : ℤ) : ℝ) *
        Real.cosh (((j.1 + 1 : ℕ) : ℝ) * (35 / 100 : ℝ))) / ((1000 : ℕ) : ℝ) := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => ?_
    simp [Int.cast_abs, div_mul_eq_mul_div]
  rw [hsum]
  exact dDivNat_mem (n := 1000) (dFoldAdd_mem fun j =>
    dScaleInt_mem |boxcarSCoeff j.1| (coshJsFn_mem j)) (by norm_num)

lemma dR2bIn_mem : dR2bIn.Mem (∑ j : Fin 10, (2 * |(boxcarRCoeff j.1 : ℝ)| / 1000) *
    Real.cosh (((j.1 + 1 : ℕ) : ℝ) * (14 / 100 : ℝ)) *
    Real.cosh (((j.1 + 1 : ℕ) : ℝ) * (35 / 100 : ℝ))) := by
  unfold dR2bIn
  have hsum : (∑ j : Fin 10, (2 * |(boxcarRCoeff j.1 : ℝ)| / 1000) *
        Real.cosh (((j.1 + 1 : ℕ) : ℝ) * (14 / 100 : ℝ)) *
        Real.cosh (((j.1 + 1 : ℕ) : ℝ) * (35 / 100 : ℝ))) =
      (∑ j : Fin 10, ((2 * |boxcarRCoeff j.1| : ℤ) : ℝ) *
        (Real.cosh (((j.1 + 1 : ℕ) : ℝ) * (14 / 100 : ℝ)) *
          Real.cosh (((j.1 + 1 : ℕ) : ℝ) * (35 / 100 : ℝ)))) / ((1000 : ℕ) : ℝ) := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => ?_
    push_cast; ring
  rw [hsum]
  exact dDivNat_mem (n := 1000) (dFoldAdd_mem fun j =>
    dScaleInt_mem (2 * |boxcarRCoeff j.1|) (dMul_mem (coshJbFn_mem j) (coshJsFn_mem j))) (by
      norm_num)

lemma dS2bIn_mem : dS2bIn.Mem (∑ j : Fin 10, (2 * |(boxcarSCoeff j.1 : ℝ)| / 1000) *
    Real.cosh (((j.1 + 1 : ℕ) : ℝ) * (14 / 100 : ℝ)) *
    Real.cosh (((j.1 + 1 : ℕ) : ℝ) * (35 / 100 : ℝ))) := by
  unfold dS2bIn
  have hsum : (∑ j : Fin 10, (2 * |(boxcarSCoeff j.1 : ℝ)| / 1000) *
        Real.cosh (((j.1 + 1 : ℕ) : ℝ) * (14 / 100 : ℝ)) *
        Real.cosh (((j.1 + 1 : ℕ) : ℝ) * (35 / 100 : ℝ))) =
      (∑ j : Fin 10, ((2 * |boxcarSCoeff j.1| : ℤ) : ℝ) *
        (Real.cosh (((j.1 + 1 : ℕ) : ℝ) * (14 / 100 : ℝ)) *
          Real.cosh (((j.1 + 1 : ℕ) : ℝ) * (35 / 100 : ℝ)))) / ((1000 : ℕ) : ℝ) := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => ?_
    push_cast; ring
  rw [hsum]
  exact dDivNat_mem (n := 1000) (dFoldAdd_mem fun j =>
    dScaleInt_mem (2 * |boxcarSCoeff j.1|) (dMul_mem (coshJbFn_mem j) (coshJsFn_mem j))) (by
      norm_num)

lemma dRB_mem : dRB.Mem (∑ j : Fin 10, (|(boxcarRCoeff j.1 : ℝ)| / 1000) *
    Real.cosh (((j.1 + 1 : ℕ) : ℝ) * (14 / 100 : ℝ))) := by
  unfold dRB
  have hsum : (∑ j : Fin 10, (|(boxcarRCoeff j.1 : ℝ)| / 1000) *
        Real.cosh (((j.1 + 1 : ℕ) : ℝ) * (14 / 100 : ℝ))) =
      (∑ j : Fin 10, ((|boxcarRCoeff j.1| : ℤ) : ℝ) *
        Real.cosh (((j.1 + 1 : ℕ) : ℝ) * (14 / 100 : ℝ))) / ((1000 : ℕ) : ℝ) := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => ?_
    simp [Int.cast_abs, div_mul_eq_mul_div]
  rw [hsum]
  exact dDivNat_mem (n := 1000) (dFoldAdd_mem fun j =>
    dScaleInt_mem |boxcarRCoeff j.1| (coshJbFn_mem j)) (by norm_num)

lemma dSB_mem : dSB.Mem (∑ j : Fin 10, (|(boxcarSCoeff j.1 : ℝ)| / 1000) *
    Real.cosh (((j.1 + 1 : ℕ) : ℝ) * (14 / 100 : ℝ))) := by
  unfold dSB
  have hsum : (∑ j : Fin 10, (|(boxcarSCoeff j.1 : ℝ)| / 1000) *
        Real.cosh (((j.1 + 1 : ℕ) : ℝ) * (14 / 100 : ℝ))) =
      (∑ j : Fin 10, ((|boxcarSCoeff j.1| : ℤ) : ℝ) *
        Real.cosh (((j.1 + 1 : ℕ) : ℝ) * (14 / 100 : ℝ))) / ((1000 : ℕ) : ℝ) := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => ?_
    simp [Int.cast_abs, div_mul_eq_mul_div]
  rw [hsum]
  exact dDivNat_mem (n := 1000) (dFoldAdd_mem fun j =>
    dScaleInt_mem |boxcarSCoeff j.1| (coshJbFn_mem j)) (by norm_num)

lemma dDenomIn_mem : dDenomIn.Mem (Real.exp ((NQUAD : ℝ) * (35 / 100 : ℝ)) - 1) := by
  have hc := boxcar_strip_dyad_checks
  have hrat : (dOfRat (NQUAD * 35) 100).Mem ((NQUAD : ℝ) * (35 / 100 : ℝ)) := by
    have h := dOfRat_mem (p := NQUAD * 35) (q := 100) (by norm_num)
    convert h using 1; push_cast; ring
  exact dSub_mem (dExp_mem hrat hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) dOne_mem

lemma dDenomOut_mem : dDenomOut.Mem (Real.exp ((NQUAD : ℝ) * (28 / 100 : ℝ)) - 1) := by
  have hc := boxcar_strip_dyad_checks
  have hrat : (dOfRat (NQUAD * 28) 100).Mem ((NQUAD : ℝ) * (28 / 100 : ℝ)) := by
    have h := dOfRat_mem (p := NQUAD * 28) (q := 100) (by norm_num)
    convert h using 1; push_cast; ring
  exact dSub_mem (dExp_mem hrat
    hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) dOne_mem

/-- All Appendix A.3 inner quadrature error bounds proved via `analytic_trapezoid_error_real`. -/
theorem boxcar_inner_quad_errors :
    |trapSumReal NQUAD boxcarF - boxcarZf| ≤ (dErrZ.hi : ℝ) / (DSCALE : ℝ) ∧
    |trapSumReal NQUAD boxcarG - boxcarZg| ≤ (dErrZ.hi : ℝ) / (DSCALE : ℝ) ∧
    |trapSumReal NQUAD boxcarFk - boxcarZfk| ≤ (dErrZ.hi : ℝ) / (DSCALE : ℝ) ∧
    |trapSumReal NQUAD boxcarGk - boxcarZgk| ≤ (dErrZ.hi : ℝ) / (DSCALE : ℝ) ∧
    |trapSumReal NQUAD (boxcarF2b (14 / 100)) - circleAvgReal (boxcarF2b (14 / 100))| ≤
      (dErr2b.hi : ℝ) / (DSCALE : ℝ) ∧
    |trapSumReal NQUAD (boxcarG2b (14 / 100)) - circleAvgReal (boxcarG2b (14 / 100))| ≤
      (dErr2b.hi : ℝ) / (DSCALE : ℝ) ∧
    (∀ j : Fin 49, |pHatR j.1 - boxcarP (quadNode j.1)| ≤ (dErrP.hi : ℝ) / (DSCALE : ℝ)) ∧
    (∀ j : Fin 49, |yHatR j.1 - boxcarY (quadNode j.1)| ≤ (dErrY.hi : ℝ) / (DSCALE : ℝ)) := by
  have hc := boxcar_strip_dyad_checks
  have hdenIn := dDenomIn_mem
  have hdenIn_pos : 0 < Real.exp ((NQUAD : ℝ) * (35 / 100 : ℝ)) - 1 :=
    lt_of_lt_of_le (div_pos (Int.cast_pos.mpr hc.1) dscale_pos) hdenIn.1
  -- Strip bounds on `|Im z| <= 35/100`:
  have hBZ_mem : dBZ.Mem ((2 : ℝ) ^ (boxcarKappa * ((dRSMax : ℝ) / (DSCALE : ℝ)))) :=
    dPow2_mem (dMul_mem dKappa_mem ⟨le_rfl, le_rfl⟩)
      hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hErrZ_mem : dErrZ.Mem (2 * ((2 : ℝ) ^ (boxcarKappa * ((dRSMax : ℝ) / (DSCALE : ℝ)))) /
      (Real.exp ((NQUAD : ℝ) * (35 / 100 : ℝ)) - 1)) :=
    dDiv_mem (by simpa using dScaleInt_mem 2 hBZ_mem) hdenIn hc.1
  have hR_le_RS : ∀ z ∈ closedStrip (35 / 100 : ℝ), ‖boxcarRC z‖ ≤ (dRSMax : ℝ) / (DSCALE : ℝ) :=
    by
    intro z hz
    refine (norm_boxcarR_C_strip z hz).trans (dRIn_mem.2.trans ?_)
    refine div_le_div_of_nonneg_right ?_ dscale_pos.le
    exact_mod_cast le_max_left dRIn.hi dSIn.hi
  have hS_le_RS : ∀ z ∈ closedStrip (35 / 100 : ℝ), ‖boxcarSC z‖ ≤ (dRSMax : ℝ) / (DSCALE : ℝ) :=
    by
    intro z hz
    refine (norm_boxcarS_C_strip z hz).trans (dSIn_mem.2.trans ?_)
    refine div_le_div_of_nonneg_right ?_ dscale_pos.le
    exact_mod_cast le_max_right dRIn.hi dSIn.hi
  have hRS_nn : 0 ≤ (dRSMax : ℝ) / (DSCALE : ℝ) :=
    (norm_nonneg (boxcarRC 0)).trans (hR_le_RS 0 (by simp [closedStrip]; norm_num))
  have hF_bd : ∀ z ∈ closedStrip (35 / 100 : ℝ),
      ‖boxcarFC z‖ ≤ (2 : ℝ) ^ (boxcarKappa * ((dRSMax : ℝ) / (DSCALE : ℝ))) := fun z hz => by
    refine (norm_cexp_log2_le (hR_le_RS z hz)).trans ?_
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    exact le_mul_of_one_le_left hRS_nn (by unfold boxcarKappa; norm_num)
  have hG_bd : ∀ z ∈ closedStrip (35 / 100 : ℝ),
      ‖boxcarGC z‖ ≤ (2 : ℝ) ^ (boxcarKappa * ((dRSMax : ℝ) / (DSCALE : ℝ))) := fun z hz => by
    refine (norm_cexp_log2_le (hS_le_RS z hz)).trans ?_
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    exact le_mul_of_one_le_left hRS_nn (by unfold boxcarKappa; norm_num)
  have hFk_bd : ∀ z ∈ closedStrip (35 / 100 : ℝ),
      ‖boxcarFkC z‖ ≤ (2 : ℝ) ^ (boxcarKappa * ((dRSMax : ℝ) / (DSCALE : ℝ))) := fun z hz => by
    refine norm_cexp_log2_le ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by unfold boxcarKappa; norm_num)]
    exact mul_le_mul_of_nonneg_left (hR_le_RS z hz) (by unfold boxcarKappa; norm_num)
  have hGk_bd : ∀ z ∈ closedStrip (35 / 100 : ℝ),
      ‖boxcarGkC z‖ ≤ (2 : ℝ) ^ (boxcarKappa * ((dRSMax : ℝ) / (DSCALE : ℝ))) := fun z hz => by
    refine norm_cexp_log2_le ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by unfold boxcarKappa; norm_num)]
    exact mul_le_mul_of_nonneg_left (hS_le_RS z hz) (by unfold boxcarKappa; norm_num)
  -- `2 * r_beta` and `2 * s_beta` bounds:
  have hB2b_mem : dB2b.Mem ((2 : ℝ) ^ ((dR2S2Max : ℝ) / (DSCALE : ℝ))) :=
    dPow2_mem ⟨le_rfl, le_rfl⟩
      hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hErr2b_mem : dErr2b.Mem (2 * ((2 : ℝ) ^ ((dR2S2Max : ℝ) / (DSCALE : ℝ))) /
      (Real.exp ((NQUAD : ℝ) * (35 / 100 : ℝ)) - 1)) :=
    dDiv_mem (by simpa using dScaleInt_mem 2 hB2b_mem) hdenIn hc.1
  have hF2b_bd : ∀ z ∈ closedStrip (35 / 100 : ℝ),
      ‖boxcarF2bC (14 / 100) z‖ ≤ (2 : ℝ) ^ ((dR2S2Max : ℝ) / (DSCALE : ℝ)) := fun z hz => by
    refine norm_cexp_log2_le ?_
    rw [norm_mul, Complex.norm_ofNat]
    have h1 := mul_le_mul_of_nonneg_left (norm_boxcarRbeta_C_strip (β := 14 / 100) z hz) (by
      norm_num : (0 : ℝ) ≤ 2)
    have h2 : 2 * ∑ j : Fin 10, (|(boxcarRCoeff j.1 : ℝ)| / 1000) *
        Real.cosh (((j.1 + 1 : ℕ) : ℝ) * (14 / 100 : ℝ)) *
        Real.cosh (((j.1 + 1 : ℕ) : ℝ) * (35 / 100 : ℝ)) =
        ∑ j : Fin 10, (2 * |(boxcarRCoeff j.1 : ℝ)| / 1000) *
        Real.cosh (((j.1 + 1 : ℕ) : ℝ) * (14 / 100 : ℝ)) *
        Real.cosh (((j.1 + 1 : ℕ) : ℝ) * (35 / 100 : ℝ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [h2] at h1
    refine h1.trans (dR2bIn_mem.2.trans ?_)
    refine div_le_div_of_nonneg_right ?_ dscale_pos.le
    exact_mod_cast le_max_left dR2bIn.hi dS2bIn.hi
  have hG2b_bd : ∀ z ∈ closedStrip (35 / 100 : ℝ),
      ‖boxcarG2bC (14 / 100) z‖ ≤ (2 : ℝ) ^ ((dR2S2Max : ℝ) / (DSCALE : ℝ)) := fun z hz => by
    refine norm_cexp_log2_le ?_
    rw [norm_mul, Complex.norm_ofNat]
    have h1 := mul_le_mul_of_nonneg_left (norm_boxcarSbeta_C_strip (β := 14 / 100) z hz) (by
      norm_num : (0 : ℝ) ≤ 2)
    have h2 : 2 * ∑ j : Fin 10, (|(boxcarSCoeff j.1 : ℝ)| / 1000) *
        Real.cosh (((j.1 + 1 : ℕ) : ℝ) * (14 / 100 : ℝ)) *
        Real.cosh (((j.1 + 1 : ℕ) : ℝ) * (35 / 100 : ℝ)) =
        ∑ j : Fin 10, (2 * |(boxcarSCoeff j.1 : ℝ)| / 1000) *
        Real.cosh (((j.1 + 1 : ℕ) : ℝ) * (14 / 100 : ℝ)) *
        Real.cosh (((j.1 + 1 : ℕ) : ℝ) * (35 / 100 : ℝ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [h2] at h1
    refine h1.trans (dS2bIn_mem.2.trans ?_)
    refine div_le_div_of_nonneg_right ?_ dscale_pos.le
    exact_mod_cast le_max_right dR2bIn.hi dS2bIn.hi
  -- `P` and `Y` convolution integrand bounds on `|Im w| <= 35/100`:
  set RSsum : ℝ :=
    (∑ j : Fin 10, (|(boxcarRCoeff j.1 : ℝ)| / 1000) * Real.cosh (((j.1 + 1 : ℕ) : ℝ) *
      (35 / 100 : ℝ))) +
    (∑ j : Fin 10, (|(boxcarSCoeff j.1 : ℝ)| / 1000) * Real.cosh (((j.1 + 1 : ℕ) : ℝ) *
      (35 / 100 : ℝ)))
  have hRSsum_mem : (dAdd dRIn dSIn).Mem RSsum := dAdd_mem dRIn_mem dSIn_mem
  have hBP_mem : dBP.Mem ((2 : ℝ) ^ RSsum) :=
    dPow2_mem hRSsum_mem
      hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hBY_mem : dBY.Mem (RSsum * (2 : ℝ) ^ RSsum) := dMul_mem hRSsum_mem hBP_mem
  have hErrP_mem : dErrP.Mem (2 * (2 : ℝ) ^ RSsum / (Real.exp ((NQUAD : ℝ) * (35 / 100 : ℝ)) -
    1)) :=
    dDiv_mem (by simpa using dScaleInt_mem 2 hBP_mem) hdenIn hc.1
  have hErrY_mem : dErrY.Mem (2 * (RSsum * (2 : ℝ) ^ RSsum) / (Real.exp ((NQUAD : ℝ) *
    (35 / 100 : ℝ)) - 1)) :=
    dDiv_mem (by simpa using dScaleInt_mem 2 hBY_mem) hdenIn hc.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (analytic_trapezoid_error_real (by decide) (by norm_num) boxcarF_C_ofReal boxcarF_C_per
      boxcarF_C_diff.differentiableOn hF_bd).trans hErrZ_mem.2
  · exact (analytic_trapezoid_error_real (by decide) (by norm_num) boxcarG_C_ofReal boxcarG_C_per
      boxcarG_C_diff.differentiableOn hG_bd).trans hErrZ_mem.2
  · exact (analytic_trapezoid_error_real (by decide) (by norm_num) boxcarFk_C_ofReal boxcarFk_C_per
      boxcarFk_C_diff.differentiableOn hFk_bd).trans hErrZ_mem.2
  · exact (analytic_trapezoid_error_real (by decide) (by norm_num) boxcarGk_C_ofReal boxcarGk_C_per
      boxcarGk_C_diff.differentiableOn hGk_bd).trans hErrZ_mem.2
  · exact (analytic_trapezoid_error_real (by decide) (by norm_num) (boxcarF2b_C_ofReal _)
      (boxcarF2b_C_per _) (boxcarF2b_C_diff _).differentiableOn hF2b_bd).trans hErr2b_mem.2
  · exact (analytic_trapezoid_error_real (by decide) (by norm_num) (boxcarG2b_C_ofReal _)
      (boxcarG2b_C_per _) (boxcarG2b_C_diff _).differentiableOn hG2b_bd).trans hErr2b_mem.2
  · intro j
    set x := quadNode j.1
    have hP_bd : ∀ w ∈ closedStrip (35 / 100 : ℝ),
        ‖boxcarFC ((x : ℂ) + w) * boxcarGC w‖ ≤ (2 : ℝ) ^ RSsum := by
      intro w hw
      have hxw : (x : ℂ) + w ∈ closedStrip (35 / 100 : ℝ) := by
        simpa [closedStrip] using hw
      rw [norm_mul]
      have h1 := norm_cexp_log2_le (norm_boxcarR_C_strip _ hxw)
      have h2 := norm_cexp_log2_le (norm_boxcarS_C_strip _ hw)
      refine (mul_le_mul h1 h2 (norm_nonneg _) (Real.rpow_nonneg (by norm_num) _)).trans_eq ?_
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    refine (analytic_trapezoid_error_real (by decide) (by norm_num)
      (h := fun w => boxcarFC ((x : ℂ) + w) * boxcarGC w)
      (hR := fun w => boxcarF (x + w) * boxcarG w)
      (fun w => by rw [← Complex.ofReal_add, boxcarF_C_ofReal, boxcarG_C_ofReal,
        Complex.ofReal_mul])
      (fun w => by
        rw [show (x : ℂ) + (w + (2 * Real.pi : ℝ)) = ((x : ℂ) + w) + (2 * Real.pi : ℝ) by ring,
          boxcarF_C_per, boxcarG_C_per])
      ((boxcarF_C_diff.comp ((differentiable_const _).add differentiable_id)).mul
        boxcarG_C_diff).differentiableOn
      hP_bd).trans hErrP_mem.2
  · intro j
    set x := quadNode j.1
    have hY_bd : ∀ w ∈ closedStrip (35 / 100 : ℝ),
        ‖boxcarFC ((x : ℂ) + w) * boxcarGC w * (boxcarRC ((x : ℂ) + w) + boxcarSC w)‖ ≤
        RSsum * (2 : ℝ) ^ RSsum := by
      intro w hw
      have hxw : (x : ℂ) + w ∈ closedStrip (35 / 100 : ℝ) := by simpa [closedStrip] using hw
      rw [norm_mul, norm_mul]
      have h1 := norm_cexp_log2_le (norm_boxcarR_C_strip _ hxw)
      have h2 := norm_cexp_log2_le (norm_boxcarS_C_strip _ hw)
      have h3 : ‖boxcarRC ((x : ℂ) + w) + boxcarSC w‖ ≤ RSsum :=
        (norm_add_le _ _).trans (add_le_add (norm_boxcarR_C_strip _ hxw)
          (norm_boxcarS_C_strip _ hw))
      have hfg : ‖boxcarFC ((x : ℂ) + w)‖ * ‖boxcarGC w‖ ≤ (2 : ℝ) ^ RSsum := by
        refine (mul_le_mul h1 h2 (norm_nonneg _) (Real.rpow_nonneg (by norm_num) _)).trans_eq ?_
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      calc
        ‖boxcarFC ((x : ℂ) + w)‖ * ‖boxcarGC w‖ * ‖boxcarRC ((x : ℂ) + w) + boxcarSC w‖
            ≤ (2 : ℝ) ^ RSsum * RSsum :=
              mul_le_mul hfg h3 (norm_nonneg _) (Real.rpow_nonneg (by norm_num) _)
        _ = RSsum * (2 : ℝ) ^ RSsum := mul_comm _ _
    refine (analytic_trapezoid_error_real (by decide) (by norm_num)
      (h := fun w => boxcarFC ((x : ℂ) + w) * boxcarGC w * (boxcarRC ((x : ℂ) + w) +
        boxcarSC w))
      (hR := fun w => boxcarF (x + w) * boxcarG w * (boxcarR (x + w) + boxcarS w))
      (fun w => by
        rw [← Complex.ofReal_add, boxcarF_C_ofReal, boxcarG_C_ofReal, boxcarR_C_ofReal,
          boxcarS_C_ofReal]
        push_cast; rfl)
      (fun w => by
        rw [show (x : ℂ) + (w + (2 * Real.pi : ℝ)) = ((x : ℂ) + w) + (2 * Real.pi : ℝ) by ring,
          boxcarF_C_per, boxcarG_C_per, boxcarR_C_per, boxcarS_C_per])
      (((boxcarF_C_diff.comp ((differentiable_const _).add differentiable_id)).mul
        boxcarG_C_diff).mul
        ((boxcarR_C_diff.comp ((differentiable_const _).add differentiable_id)).add
          boxcarS_C_diff)).differentiableOn
      hY_bd).trans hErrY_mem.2

/-- Propagated inner quadrature errors on `log2 Z_f, log2 Z_g, H, L, B` at every quadrature node. -/
lemma boxcar_inner_log_errors :
    (zfTrueLo : ℝ) / (DSCALE : ℝ) ≤ boxcarZf ∧
    (zgTrueLo : ℝ) / (DSCALE : ℝ) ≤ boxcarZg ∧
    |Real.logb 2 boxcarZf - Real.logb 2 (trapSumReal NQUAD boxcarF)| ≤
      (dELogZf.hi : ℝ) / (DSCALE : ℝ) ∧
    |Real.logb 2 boxcarZg - Real.logb 2 (trapSumReal NQUAD boxcarG)| ≤
      (dELogZg.hi : ℝ) / (DSCALE : ℝ) ∧
    |boxcarH - hHatR| ≤ (dEH.hi : ℝ) / (DSCALE : ℝ) ∧
    (∀ j : Fin 49, |boxcarL (quadNode j.1) - lHatR j.1| ≤ (dEL.hi : ℝ) / (DSCALE : ℝ) ∧
                   |boxcarB (quadNode j.1) - bHatR j.1| ≤ (dEB.hi : ℝ) / (DSCALE : ℝ)) := by
  have hc := boxcar_strip_dyad_checks
  obtain ⟨hZf, hZg, hZfk, hZgk, _, _, hP, hY⟩ := boxcar_inner_quad_errors
  have hZf_lo : (zfTrueLo : ℝ) / (DSCALE : ℝ) ≤ boxcarZf := by
    have h1 := (abs_le.mp hZf).2
    have h2 := dZfHat_mem.1
    unfold zfTrueLo; push_cast; rw [sub_div]; linarith
  have hZg_lo : (zgTrueLo : ℝ) / (DSCALE : ℝ) ≤ boxcarZg := by
    have h1 := (abs_le.mp hZg).2
    have h2 := dZgHat_mem.1
    unfold zgTrueLo; push_cast; rw [sub_div]; linarith
  have hZfk_lo : (zfkTrueLo : ℝ) / (DSCALE : ℝ) ≤ boxcarZfk := by
    have h1 := (abs_le.mp hZfk).2
    have h2 := dZfkHat_mem.1
    unfold zfkTrueLo; push_cast; rw [sub_div]; linarith
  have hZgk_lo : (zgkTrueLo : ℝ) / (DSCALE : ℝ) ≤ boxcarZgk := by
    have h1 := (abs_le.mp hZgk).2
    have h2 := dZgkHat_mem.1
    unfold zgkTrueLo; push_cast; rw [sub_div]; linarith
  have hErrZ_nn : (0 : ℝ) ≤ (dErrZ.hi : ℝ) / (DSCALE : ℝ) := (abs_nonneg _).trans hZf
  have hZf_hat_lo : (zfTrueLo : ℝ) / (DSCALE : ℝ) ≤ trapSumReal NQUAD boxcarF := by
    have h2 := dZfHat_mem.1; unfold zfTrueLo; push_cast; rw [sub_div]; linarith
  have hZg_hat_lo : (zgTrueLo : ℝ) / (DSCALE : ℝ) ≤ trapSumReal NQUAD boxcarG := by
    have h2 := dZgHat_mem.1; unfold zgTrueLo; push_cast; rw [sub_div]; linarith
  have hZfk_hat_lo : (zfkTrueLo : ℝ) / (DSCALE : ℝ) ≤ trapSumReal NQUAD boxcarFk := by
    have h2 := dZfkHat_mem.1; unfold zfkTrueLo; push_cast; rw [sub_div]; linarith
  have hZgk_hat_lo : (zgkTrueLo : ℝ) / (DSCALE : ℝ) ≤ trapSumReal NQUAD boxcarGk := by
    have h2 := dZgkHat_mem.1; unfold zgkTrueLo; push_cast; rw [sub_div]; linarith
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hErrZ_mem0 : (⟨0, dErrZ.hi⟩ : Dyad).Mem ((dErrZ.hi : ℝ) / (DSCALE : ℝ)) :=
    ⟨by simpa using hErrZ_nn, le_rfl⟩
  have hErrZ_zero : (⟨0, dErrZ.hi⟩ : Dyad).Mem (0 : ℝ) :=
    ⟨by simp, hErrZ_nn⟩
  have heLogZf : |Real.logb 2 boxcarZf - Real.logb 2 (trapSumReal NQUAD boxcarF)| ≤
      (dELogZf.hi : ℝ) / (DSCALE : ℝ) := by
    have hm_pos : 0 < (zfTrueLo : ℝ) / (DSCALE : ℝ) :=
      div_pos (Int.cast_pos.mpr hc.2.2.1) dscale_pos
    have h1 := abs_logb_sub_le hm_pos hZf_lo hZf_hat_lo
    rw [abs_sub_comm boxcarZf] at h1
    have h2 : |trapSumReal NQUAD boxcarF - boxcarZf| / ((zfTrueLo : ℝ) / (DSCALE : ℝ) *
      Real.log 2) ≤
        ((dErrZ.hi : ℝ) / (DSCALE : ℝ)) / ((zfTrueLo : ℝ) / (DSCALE : ℝ) * Real.log 2) :=
      div_le_div_of_nonneg_right hZf (mul_pos hm_pos hln2_pos).le
    have hmem : dELogZf.Mem (((dErrZ.hi : ℝ) / (DSCALE : ℝ)) /
        ((zfTrueLo : ℝ) / (DSCALE : ℝ) * Real.log 2)) :=
      dDiv_mem hErrZ_mem0 (dMul_mem ⟨le_rfl, le_rfl⟩ dLn2_mem)
        hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    exact (h1.trans h2).trans hmem.2
  have heLogZg : |Real.logb 2 boxcarZg - Real.logb 2 (trapSumReal NQUAD boxcarG)| ≤
      (dELogZg.hi : ℝ) / (DSCALE : ℝ) := by
    have hm_pos : 0 < (zgTrueLo : ℝ) / (DSCALE : ℝ) :=
      div_pos (Int.cast_pos.mpr hc.2.2.2.1) dscale_pos
    have h1 := abs_logb_sub_le hm_pos hZg_lo hZg_hat_lo
    rw [abs_sub_comm boxcarZg] at h1
    have h2 := div_le_div_of_nonneg_right hZg (mul_pos hm_pos hln2_pos).le
    have hmem : dELogZg.Mem (((dErrZ.hi : ℝ) / (DSCALE : ℝ)) /
        ((zgTrueLo : ℝ) / (DSCALE : ℝ) * Real.log 2)) :=
      dDiv_mem hErrZ_mem0 (dMul_mem ⟨le_rfl, le_rfl⟩ dLn2_mem)
        hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    exact (h1.trans h2).trans hmem.2
  have heLogZfk : |Real.logb 2 boxcarZfk - Real.logb 2 (trapSumReal NQUAD boxcarFk)| ≤
      (dELogZfk.hi : ℝ) / (DSCALE : ℝ) := by
    have hm_pos : 0 < (zfkTrueLo : ℝ) / (DSCALE : ℝ) :=
      div_pos (Int.cast_pos.mpr hc.2.2.2.2.1) dscale_pos
    have h1 := abs_logb_sub_le hm_pos hZfk_lo hZfk_hat_lo
    rw [abs_sub_comm boxcarZfk] at h1
    have h2 := div_le_div_of_nonneg_right hZfk (mul_pos hm_pos hln2_pos).le
    have hmem : dELogZfk.Mem (((dErrZ.hi : ℝ) / (DSCALE : ℝ)) /
        ((zfkTrueLo : ℝ) / (DSCALE : ℝ) * Real.log 2)) :=
      dDiv_mem hErrZ_mem0 (dMul_mem ⟨le_rfl, le_rfl⟩ dLn2_mem)
        hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    exact (h1.trans h2).trans hmem.2
  have heLogZgk : |Real.logb 2 boxcarZgk - Real.logb 2 (trapSumReal NQUAD boxcarGk)| ≤
      (dELogZgk.hi : ℝ) / (DSCALE : ℝ) := by
    have hm_pos : 0 < (zgkTrueLo : ℝ) / (DSCALE : ℝ) :=
      div_pos (Int.cast_pos.mpr hc.2.2.2.2.2.1) dscale_pos
    have h1 := abs_logb_sub_le hm_pos hZgk_lo hZgk_hat_lo
    rw [abs_sub_comm boxcarZgk] at h1
    have h2 := div_le_div_of_nonneg_right hZgk (mul_pos hm_pos hln2_pos).le
    have hmem : dELogZgk.Mem (((dErrZ.hi : ℝ) / (DSCALE : ℝ)) /
        ((zgkTrueLo : ℝ) / (DSCALE : ℝ) * Real.log 2)) :=
      dDiv_mem hErrZ_mem0 (dMul_mem ⟨le_rfl, le_rfl⟩ dLn2_mem)
        hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    exact (h1.trans h2).trans hmem.2
  have hdELogZf_0 : dELogZf.Mem (0 : ℝ) := by
    unfold dELogZf
    simpa using dDiv_mem hErrZ_zero (dMul_mem ⟨le_rfl, le_rfl⟩ dLn2_mem)
      hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hdELogZg_0 : dELogZg.Mem (0 : ℝ) := by
    unfold dELogZg
    simpa using dDiv_mem hErrZ_zero (dMul_mem ⟨le_rfl, le_rfl⟩ dLn2_mem)
      hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hdELogZfk_0 : dELogZfk.Mem (0 : ℝ) := by
    unfold dELogZfk
    simpa using dDiv_mem hErrZ_zero (dMul_mem ⟨le_rfl, le_rfl⟩ dLn2_mem)
      hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hdELogZgk_0 : dELogZgk.Mem (0 : ℝ) := by
    unfold dELogZgk
    simpa using dDiv_mem hErrZ_zero (dMul_mem ⟨le_rfl, le_rfl⟩ dLn2_mem)
      hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have heH : |boxcarH - hHatR| ≤ (dEH.hi : ℝ) / (DSCALE : ℝ) := by
    have htri : |boxcarH - hHatR| ≤
        |Real.logb 2 boxcarZfk - Real.logb 2 (trapSumReal NQUAD boxcarFk)| +
        |Real.logb 2 boxcarZgk - Real.logb 2 (trapSumReal NQUAD boxcarGk)| +
        boxcarKappa * (|Real.logb 2 boxcarZf - Real.logb 2 (trapSumReal NQUAD boxcarF)| +
                       |Real.logb 2 boxcarZg - Real.logb 2 (trapSumReal NQUAD boxcarG)|) := by
      have hdiff : boxcarH - hHatR =
          (Real.logb 2 boxcarZfk - Real.logb 2 (trapSumReal NQUAD boxcarFk)) +
          (Real.logb 2 boxcarZgk - Real.logb 2 (trapSumReal NQUAD boxcarGk)) +
          (-(boxcarKappa * ((Real.logb 2 boxcarZf - Real.logb 2 (trapSumReal NQUAD boxcarF)) +
                            (Real.logb 2 boxcarZg - Real.logb 2 (trapSumReal NQUAD boxcarG))))) :=
                              by
        unfold boxcarH hHatR; ring
      rw [hdiff]
      have h1 := abs_add_le
        ((Real.logb 2 boxcarZfk - Real.logb 2 (trapSumReal NQUAD boxcarFk)) +
         (Real.logb 2 boxcarZgk - Real.logb 2 (trapSumReal NQUAD boxcarGk)))
        (-(boxcarKappa * ((Real.logb 2 boxcarZf - Real.logb 2 (trapSumReal NQUAD boxcarF)) +
                          (Real.logb 2 boxcarZg - Real.logb 2 (trapSumReal NQUAD boxcarG)))))
      have h2 := abs_add_le
        (Real.logb 2 boxcarZfk - Real.logb 2 (trapSumReal NQUAD boxcarFk))
        (Real.logb 2 boxcarZgk - Real.logb 2 (trapSumReal NQUAD boxcarGk))
      have h3 := abs_add_le
        (Real.logb 2 boxcarZf - Real.logb 2 (trapSumReal NQUAD boxcarF))
        (Real.logb 2 boxcarZg - Real.logb 2 (trapSumReal NQUAD boxcarG))
      have hkpos : (0 : ℝ) < boxcarKappa := by unfold boxcarKappa; norm_num
      rw [abs_neg, abs_mul, abs_of_pos hkpos] at h1
      have h4 := mul_le_mul_of_nonneg_left h3 hkpos.le
      linarith
    have hmem_zfk : dELogZfk.Mem |Real.logb 2 boxcarZfk -
      Real.logb 2 (trapSumReal NQUAD boxcarFk)| :=
      ⟨hdELogZfk_0.1.trans (abs_nonneg _), heLogZfk⟩
    have hmem_zgk : dELogZgk.Mem |Real.logb 2 boxcarZgk -
      Real.logb 2 (trapSumReal NQUAD boxcarGk)| :=
      ⟨hdELogZgk_0.1.trans (abs_nonneg _), heLogZgk⟩
    have hmem_zf : dELogZf.Mem |Real.logb 2 boxcarZf - Real.logb 2 (trapSumReal NQUAD boxcarF)| :=
      ⟨hdELogZf_0.1.trans (abs_nonneg _), heLogZf⟩
    have hmem_zg : dELogZg.Mem |Real.logb 2 boxcarZg - Real.logb 2 (trapSumReal NQUAD boxcarG)| :=
      ⟨hdELogZg_0.1.trans (abs_nonneg _), heLogZg⟩
    exact htri.trans (dAdd_mem (dAdd_mem hmem_zfk hmem_zgk) (dMul_mem dKappa_mem
      (dAdd_mem hmem_zf hmem_zg))).2
  refine ⟨hZf_lo, hZg_lo, heLogZf, heLogZg, heH, ?_⟩
  intro j
  have hPj := hP j
  have hYj := hY j
  have hPmem := pConvFn_mem j
  have hYmem := yConvFn_mem j
  have hj_bd := hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 j
  have hPhat_lo : (pMinLo : ℝ) / (DSCALE : ℝ) ≤ pHatR j.1 :=
    (div_le_div_of_nonneg_right (Int.cast_le.mpr hj_bd.1) dscale_pos.le).trans hPmem.1
  have hErrP_nn : (0 : ℝ) ≤ (dErrP.hi : ℝ) / (DSCALE : ℝ) := (abs_nonneg _).trans hPj
  have hErrY_nn : (0 : ℝ) ≤ (dErrY.hi : ℝ) / (DSCALE : ℝ) := (abs_nonneg _).trans hYj
  have hPtrue_lo : (pTrueLo : ℝ) / (DSCALE : ℝ) ≤ boxcarP (quadNode j.1) := by
    have h1 := (abs_le.mp hPj).2
    unfold pTrueLo; push_cast; rw [sub_div]; linarith
  have hPhat_lo2 : (pTrueLo : ℝ) / (DSCALE : ℝ) ≤ pHatR j.1 := by
    unfold pTrueLo; push_cast; rw [sub_div]; linarith
  have hpTrue_pos : 0 < (pTrueLo : ℝ) / (DSCALE : ℝ) :=
    div_pos (Int.cast_pos.mpr hc.2.2.2.2.2.2.1) dscale_pos
  have hpMin_pos : 0 < (pMinLo : ℝ) / (DSCALE : ℝ) :=
    div_pos (Int.cast_pos.mpr hc.2.2.2.2.2.2.2.1) dscale_pos
  have hErrP_mem0 : (⟨0, dErrP.hi⟩ : Dyad).Mem ((dErrP.hi : ℝ) / (DSCALE : ℝ)) :=
    ⟨by simpa using hErrP_nn, le_rfl⟩
  have hErrP_zero : (⟨0, dErrP.hi⟩ : Dyad).Mem (0 : ℝ) := ⟨by simp, hErrP_nn⟩
  have hErrY_mem0 : (⟨0, dErrY.hi⟩ : Dyad).Mem ((dErrY.hi : ℝ) / (DSCALE : ℝ)) :=
    ⟨by simpa using hErrY_nn, le_rfl⟩
  have hErrY_zero : (⟨0, dErrY.hi⟩ : Dyad).Mem (0 : ℝ) := ⟨by simp, hErrY_nn⟩
  have heLogP : |Real.logb 2 (boxcarP (quadNode j.1)) - Real.logb 2 (pHatR j.1)| ≤
      (dELogP.hi : ℝ) / (DSCALE : ℝ) := by
    have h1 := abs_logb_sub_le hpTrue_pos hPtrue_lo hPhat_lo2
    rw [abs_sub_comm (boxcarP (quadNode j.1))] at h1
    have h2 := div_le_div_of_nonneg_right hPj (mul_pos hpTrue_pos hln2_pos).le
    have hmem : dELogP.Mem (((dErrP.hi : ℝ) / (DSCALE : ℝ)) /
        ((pTrueLo : ℝ) / (DSCALE : ℝ) * Real.log 2)) :=
      dDiv_mem hErrP_mem0 (dMul_mem ⟨le_rfl, le_rfl⟩ dLn2_mem)
        hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    exact (h1.trans h2).trans hmem.2
  have hdELogP_0 : dELogP.Mem (0 : ℝ) := by
    unfold dELogP
    simpa using dDiv_mem hErrP_zero (dMul_mem ⟨le_rfl, le_rfl⟩ dLn2_mem)
      hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmem_zf : dELogZf.Mem |Real.logb 2 boxcarZf - Real.logb 2 (trapSumReal NQUAD boxcarF)| :=
    ⟨hdELogZf_0.1.trans (abs_nonneg _), heLogZf⟩
  have hmem_zg : dELogZg.Mem |Real.logb 2 boxcarZg - Real.logb 2 (trapSumReal NQUAD boxcarG)| :=
    ⟨hdELogZg_0.1.trans (abs_nonneg _), heLogZg⟩
  have hmem_p : dELogP.Mem |Real.logb 2 (boxcarP (quadNode j.1)) - Real.logb 2 (pHatR j.1)| :=
    ⟨hdELogP_0.1.trans (abs_nonneg _), heLogP⟩
  constructor
  · have htri : |boxcarL (quadNode j.1) - lHatR j.1| ≤
        |Real.logb 2 (boxcarP (quadNode j.1)) - Real.logb 2 (pHatR j.1)| +
        (|Real.logb 2 boxcarZf - Real.logb 2 (trapSumReal NQUAD boxcarF)| +
         |Real.logb 2 boxcarZg - Real.logb 2 (trapSumReal NQUAD boxcarG)|) := by
      have hdiff : boxcarL (quadNode j.1) - lHatR j.1 =
          (Real.logb 2 (boxcarP (quadNode j.1)) - Real.logb 2 (pHatR j.1)) +
          (-(Real.logb 2 boxcarZf - Real.logb 2 (trapSumReal NQUAD boxcarF)) +
           -(Real.logb 2 boxcarZg - Real.logb 2 (trapSumReal NQUAD boxcarG))) := by
        unfold boxcarL lHatR; ring
      rw [hdiff]
      have h1 := abs_add_le
        (Real.logb 2 (boxcarP (quadNode j.1)) - Real.logb 2 (pHatR j.1))
        (-(Real.logb 2 boxcarZf - Real.logb 2 (trapSumReal NQUAD boxcarF)) +
         -(Real.logb 2 boxcarZg - Real.logb 2 (trapSumReal NQUAD boxcarG)))
      have h2 := abs_add_le
        (-(Real.logb 2 boxcarZf - Real.logb 2 (trapSumReal NQUAD boxcarF)))
        (-(Real.logb 2 boxcarZg - Real.logb 2 (trapSumReal NQUAD boxcarG)))
      rw [abs_neg, abs_neg] at h2
      linarith
    exact htri.trans (dAdd_mem hmem_p (dAdd_mem hmem_zf hmem_zg)).2
  · -- `|Y/P - Y_hat/P_hat| <= err_Y / P_true_lo + |Y_hat| * err_P / (P_true_lo * P_min_lo)`
    have hPpos : 0 < boxcarP (quadNode j.1) := lt_of_lt_of_le hpTrue_pos hPtrue_lo
    have hPhat_pos : 0 < pHatR j.1 := lt_of_lt_of_le hpMin_pos hPhat_lo
    have hYhat_abs : |yHatR j.1| ≤ (yAbsMax : ℝ) / (DSCALE : ℝ) :=
      (dAbsHi_ge hYmem).trans (div_le_div_of_nonneg_right (Int.cast_le.mpr hj_bd.2) dscale_pos.le)
    have hYabs_nn : (0 : ℝ) ≤ (yAbsMax : ℝ) / (DSCALE : ℝ) := (abs_nonneg _).trans hYhat_abs
    have hYP_diff : |boxcarY (quadNode j.1) / boxcarP (quadNode j.1) - yHatR j.1 / pHatR j.1| ≤
        ((dErrY.hi : ℝ) / (DSCALE : ℝ)) / ((pTrueLo : ℝ) / (DSCALE : ℝ)) +
        ((yAbsMax : ℝ) / (DSCALE : ℝ) * ((dErrP.hi : ℝ) / (DSCALE : ℝ))) /
          (((pTrueLo : ℝ) / (DSCALE : ℝ)) * ((pMinLo : ℝ) / (DSCALE : ℝ))) := by
      have hid : boxcarY (quadNode j.1) / boxcarP (quadNode j.1) - yHatR j.1 / pHatR j.1 =
          (boxcarY (quadNode j.1) - yHatR j.1) / boxcarP (quadNode j.1) +
          (yHatR j.1 * (pHatR j.1 - boxcarP (quadNode j.1))) / (boxcarP (quadNode j.1) *
            pHatR j.1) := by
        field_simp [hPpos.ne', hPhat_pos.ne']; ring
      rw [hid]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_div, abs_of_pos hPpos, abs_sub_comm]
        exact div_le_div₀ hErrY_nn hYj hpTrue_pos hPtrue_lo
      · rw [abs_div, abs_mul, abs_of_pos (mul_pos hPpos hPhat_pos)]
        refine div_le_div₀ (mul_nonneg hYabs_nn hErrP_nn)
          (mul_le_mul hYhat_abs hPj (abs_nonneg _) hYabs_nn)
          (mul_pos hpTrue_pos hpMin_pos)
          (mul_le_mul hPtrue_lo hPhat_lo hpMin_pos.le hPpos.le)
    have hYP_mem : dEYP.Mem
        (((dErrY.hi : ℝ) / (DSCALE : ℝ)) / ((pTrueLo : ℝ) / (DSCALE : ℝ)) +
         ((yAbsMax : ℝ) / (DSCALE : ℝ) * ((dErrP.hi : ℝ) / (DSCALE : ℝ))) /
           (((pTrueLo : ℝ) / (DSCALE : ℝ)) * ((pMinLo : ℝ) / (DSCALE : ℝ)))) :=
      dAdd_mem
        (dDiv_mem hErrY_mem0 ⟨le_rfl, le_rfl⟩ hc.2.2.2.2.2.2.1)
        (dDiv_mem (dMul_mem ⟨by simpa using hYabs_nn, le_rfl⟩ hErrP_mem0)
          (dMul_mem ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩)
          hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    have hdEYP_0 : dEYP.Mem (0 : ℝ) := by
      unfold dEYP
      have h1 := dDiv_mem hErrY_zero (⟨le_rfl, le_rfl⟩ : (⟨pTrueLo,
        pTrueLo⟩ : Dyad).Mem _) hc.2.2.2.2.2.2.1
      have h2 := dDiv_mem (dMul_mem (⟨by simp, hYabs_nn⟩ : (⟨0, yAbsMax⟩ : Dyad).Mem 0) hErrP_zero)
        (dMul_mem (⟨le_rfl, le_rfl⟩ : (⟨pTrueLo, pTrueLo⟩ : Dyad).Mem _)
          (⟨le_rfl, le_rfl⟩ : (⟨pMinLo, pMinLo⟩ : Dyad).Mem _))
        hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      simpa using dAdd_mem h1 h2
    have hmem_yp : dEYP.Mem |boxcarY (quadNode j.1) / boxcarP (quadNode j.1) -
      yHatR j.1 / pHatR j.1| :=
      ⟨hdEYP_0.1.trans (abs_nonneg _), hYP_diff.trans hYP_mem.2⟩
    have htri : |boxcarB (quadNode j.1) - bHatR j.1| ≤
        |boxcarY (quadNode j.1) / boxcarP (quadNode j.1) - yHatR j.1 / pHatR j.1| +
        (|Real.logb 2 boxcarZf - Real.logb 2 (trapSumReal NQUAD boxcarF)| +
         |Real.logb 2 boxcarZg - Real.logb 2 (trapSumReal NQUAD boxcarG)|) := by
      have hdiff : boxcarB (quadNode j.1) - bHatR j.1 =
          (boxcarY (quadNode j.1) / boxcarP (quadNode j.1) - yHatR j.1 / pHatR j.1) +
          (-(Real.logb 2 boxcarZf - Real.logb 2 (trapSumReal NQUAD boxcarF)) +
           -(Real.logb 2 boxcarZg - Real.logb 2 (trapSumReal NQUAD boxcarG))) := by
        unfold boxcarB bHatR; ring
      rw [hdiff]
      have h1 := abs_add_le
        (boxcarY (quadNode j.1) / boxcarP (quadNode j.1) - yHatR j.1 / pHatR j.1)
        (-(Real.logb 2 boxcarZf - Real.logb 2 (trapSumReal NQUAD boxcarF)) +
         -(Real.logb 2 boxcarZg - Real.logb 2 (trapSumReal NQUAD boxcarG)))
      have h2 := abs_add_le
        (-(Real.logb 2 boxcarZf - Real.logb 2 (trapSumReal NQUAD boxcarF)))
        (-(Real.logb 2 boxcarZg - Real.logb 2 (trapSumReal NQUAD boxcarG)))
      rw [abs_neg, abs_neg] at h2
      linarith
    exact htri.trans (dAdd_mem hmem_yp (dAdd_mem hmem_zf hmem_zg)).2

/-- Zero lies inside the error intervals `dEL`, `dEB`, `dEH` (instant via `dDiv_mem`/`dAdd_mem`). -/
lemma boxcar_err_dyad_zero : dEL.Mem 0 ∧ dEB.Mem 0 ∧ dEH.Mem 0 := by
  have hc := boxcar_strip_dyad_checks
  obtain ⟨hZf, _, _, _, _, _, hP, hY⟩ := boxcar_inner_quad_errors
  have hErrZ_zero : (⟨0, dErrZ.hi⟩ : Dyad).Mem (0 : ℝ) := ⟨by simp, (abs_nonneg _).trans hZf⟩
  have hErrP_zero : (⟨0, dErrP.hi⟩ : Dyad).Mem (0 : ℝ) := ⟨by simp, (abs_nonneg _).trans (hP ⟨0, by
    decide⟩)⟩
  have hErrY_zero : (⟨0, dErrY.hi⟩ : Dyad).Mem (0 : ℝ) := ⟨by simp, (abs_nonneg _).trans (hY ⟨0, by
    decide⟩)⟩
  have hYabs_nn : (0 : ℝ) ≤ (yAbsMax : ℝ) / (DSCALE : ℝ) :=
    (abs_nonneg _).trans ((dAbsHi_ge (yConvFn_mem ⟨0, by decide⟩)).trans
      (div_le_div_of_nonneg_right (Int.cast_le.mpr
        (hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ⟨0, by
          decide⟩).2) dscale_pos.le))
  have hzf : dELogZf.Mem 0 := by
    unfold dELogZf
    simpa using dDiv_mem hErrZ_zero (dMul_mem ⟨le_rfl, le_rfl⟩ dLn2_mem)
      hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hzg : dELogZg.Mem 0 := by
    unfold dELogZg
    simpa using dDiv_mem hErrZ_zero (dMul_mem ⟨le_rfl, le_rfl⟩ dLn2_mem)
      hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hzfk : dELogZfk.Mem 0 := by
    unfold dELogZfk
    simpa using dDiv_mem hErrZ_zero (dMul_mem ⟨le_rfl, le_rfl⟩ dLn2_mem)
      hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hzgk : dELogZgk.Mem 0 := by
    unfold dELogZgk
    simpa using dDiv_mem hErrZ_zero (dMul_mem ⟨le_rfl, le_rfl⟩ dLn2_mem)
      hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hp : dELogP.Mem 0 := by
    unfold dELogP
    simpa using dDiv_mem hErrP_zero (dMul_mem ⟨le_rfl, le_rfl⟩ dLn2_mem)
      hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hyp : dEYP.Mem 0 := by
    unfold dEYP
    have h1 := dDiv_mem hErrY_zero (⟨le_rfl, le_rfl⟩ : (⟨pTrueLo,
      pTrueLo⟩ : Dyad).Mem _) hc.2.2.2.2.2.2.1
    have h2 := dDiv_mem (dMul_mem (⟨by simp, hYabs_nn⟩ : (⟨0, yAbsMax⟩ : Dyad).Mem 0) hErrP_zero)
      (dMul_mem (⟨le_rfl, le_rfl⟩ : (⟨pTrueLo, pTrueLo⟩ : Dyad).Mem _)
        (⟨le_rfl, le_rfl⟩ : (⟨pMinLo, pMinLo⟩ : Dyad).Mem _))
      hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    simpa using dAdd_mem h1 h2
  refine ⟨?_, ?_, ?_⟩
  · unfold dEL; simpa using dAdd_mem hp (dAdd_mem hzf hzg)
  · unfold dEB; simpa using dAdd_mem hyp (dAdd_mem hzf hzg)
  · unfold dEH; simpa using dAdd_mem (dAdd_mem hzfk hzgk) (dMul_mem dKappa_mem (dAdd_mem hzf hzg))


end Papers.subset_sum_product_0488
