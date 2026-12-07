module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Papers.subset_sum_product_0488.BoxcarInnerQuad

/-!
# Boxcar-10 Analytic Filtering Certificate (Appendix A.4, Prop. 3.1, Cert B & Cert A)

Proves with ZERO `sorry`, ZERO `axiom`, and ZERO `native_decide`:
1. `boxcar10_Q_strip_bound`: `|z.im| <= 28/100 -> ‖boxcarQC z - 1‖ <= 43/100 < 1`;
2. `boxcar10_prop_3_1_certB`: BOTH continuous filtering moments strictly `< 2^(51748/100000)`
   at M3 Cert B (`tau = 48883/100000`, `eta = 51759/100000`, `c1 = 834/100`, `c2 = 814/100`);
3. `boxcar10_prop_3_1_certA`: BOTH continuous filtering moments strictly `< 2^(51828/100000)`
   at M3 Cert A (`tau = 48954/100000`, `eta = 51840/100000`, `c1 = 833/100`, `c2 = 814/100`);
4. `certB_exponents_certified` (`0.48885 n`, `beta = 14/37`, `K = 15`, sharpened Lemma 5.2) and
   `certA_exponents_certified` (`0.48956 n`, `beta = 1/2`, `K = 16`).
-/

public section

namespace Papers.subset_sum_product_0488

open scoped BigOperators

/-! ### Part 4: Appendix A.4 Strip Bounds (`|Q - 1| <= 0.43`) & Proposition 3.1 (Cert B & Cert A) -/

lemma boxcar_L2_strip_bounds :
    circleAvgReal (fun w => ‖boxcarfC ((w : ℂ) + ((14 / 100 : ℝ) : ℂ) * Complex.I)‖ ^ 2) ≤
      (dNf2Ub.hi : ℝ) / (DSCALE : ℝ) ∧
    circleAvgReal (fun w => ‖boxcargC ((w : ℂ) + ((14 / 100 : ℝ) : ℂ) * Complex.I)‖ ^ 2) ≤
      (dNg2Ub.hi : ℝ) / (DSCALE : ℝ) := by
  have hc := boxcar_strip_dyad_checks
  obtain ⟨_, _, _, _, h2bF, h2bG, _, _⟩ := boxcar_inner_quad_errors
  obtain ⟨hZf_lo, hZg_lo, _, _, _, _⟩ := boxcar_inner_log_errors
  have hZf_pos : 0 < (zfTrueLo : ℝ) / (DSCALE : ℝ) := div_pos (Int.cast_pos.mpr hc.2.2.1) dscale_pos
  have hZg_pos : 0 < (zgTrueLo : ℝ) / (DSCALE : ℝ) :=
    div_pos (Int.cast_pos.mpr hc.2.2.2.1) dscale_pos
  have hreF : ∀ w : ℝ, ‖boxcarFC ((w : ℂ) + ((14 / 100 : ℝ) : ℂ) * Complex.I)‖ ^ 2 =
      boxcarF2b (14 / 100) w := fun w => by
    unfold boxcarFC boxcarF2b
    rw [norm_cexp_sq_eq_exp_two_re, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    have hre : (boxcarRC ((w : ℂ) + ((14 / 100 : ℝ) : ℂ) * Complex.I) * (Real.log 2 : ℂ)).re =
        boxcarRbeta (14 / 100) w * Real.log 2 := by
      unfold boxcarRC boxcarRbeta
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.re_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have hcR : (((boxcarRCoeff j.1 : ℂ) / 1000) *
          Complex.cos (((j.1 + 1 : ℕ) : ℂ) * ((w : ℂ) + ((14 / 100 : ℝ) : ℂ) * Complex.I))).re =
          ((boxcarRCoeff j.1 : ℝ) / 1000) *
            (Complex.cos (((j.1 + 1 : ℕ) : ℂ) * ((w : ℂ) + ((14 / 100 : ℝ) : ℂ) * Complex.I))).re :=
              by
        have hrat : ((boxcarRCoeff j.1 : ℂ) / 1000) = (((boxcarRCoeff j.1 : ℝ) / 1000 : ℝ) : ℂ) :=
          by
          push_cast; rfl
        rw [hrat, Complex.re_ofReal_mul]
      rw [hcR, re_cos_mul_add_mul_I (j.1 + 1) w (14 / 100)]
      ring
    rw [hre]; ring
  have hreG : ∀ w : ℝ, ‖boxcarGC ((w : ℂ) + ((14 / 100 : ℝ) : ℂ) * Complex.I)‖ ^ 2 =
      boxcarG2b (14 / 100) w := fun w => by
    unfold boxcarGC boxcarG2b
    rw [norm_cexp_sq_eq_exp_two_re, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    have hre : (boxcarSC ((w : ℂ) + ((14 / 100 : ℝ) : ℂ) * Complex.I) * (Real.log 2 : ℂ)).re =
        boxcarSbeta (14 / 100) w * Real.log 2 := by
      unfold boxcarSC boxcarSbeta
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.re_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have hcS : (((boxcarSCoeff j.1 : ℂ) / 1000) *
          Complex.cos (((j.1 + 1 : ℕ) : ℂ) * ((w : ℂ) + ((14 / 100 : ℝ) : ℂ) * Complex.I))).re =
          ((boxcarSCoeff j.1 : ℝ) / 1000) *
            (Complex.cos (((j.1 + 1 : ℕ) : ℂ) * ((w : ℂ) + ((14 / 100 : ℝ) : ℂ) * Complex.I))).re :=
              by
        have hrat : ((boxcarSCoeff j.1 : ℂ) / 1000) = (((boxcarSCoeff j.1 : ℝ) / 1000 : ℝ) : ℂ) :=
          by
          push_cast; rfl
        rw [hrat, Complex.re_ofReal_mul]
      rw [hcS, re_cos_mul_add_mul_I (j.1 + 1) w (14 / 100)]
      ring
    rw [hre]; ring
  have hErr2b_nn : 0 ≤ (dErr2b.hi : ℝ) / (DSCALE : ℝ) := (abs_nonneg _).trans h2bF
  constructor
  · have hrew : (fun w : ℝ => ‖boxcarfC ((w : ℂ) + ((14 / 100 : ℝ) : ℂ) * Complex.I)‖ ^ 2) =
        fun w : ℝ => boxcarF2b (14 / 100) w / (boxcarZf * boxcarZf) := by
      funext w
      unfold boxcarfC
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hZf_pos hZf_lo),
        div_pow, hreF w, sq]
    rw [hrew]
    have hdiv_avg : circleAvgReal (fun w => boxcarF2b (14 / 100) w / (boxcarZf * boxcarZf)) =
        circleAvgReal (boxcarF2b (14 / 100)) / (boxcarZf * boxcarZf) := by
      unfold circleAvgReal
      rw [intervalIntegral.integral_div]; ring
    rw [hdiv_avg]
    have hnum_le : circleAvgReal (boxcarF2b (14 / 100)) ≤
        (dT2rb.hi : ℝ) / (DSCALE : ℝ) + (dErr2b.hi : ℝ) / (DSCALE : ℝ) := by
      linarith [(abs_le.mp h2bF).1, dT2rb_mem.2]
    have hmem : dNf2Ub.Mem (((dT2rb.hi : ℝ) / (DSCALE : ℝ) + (dErr2b.hi : ℝ) / (DSCALE : ℝ)) /
        (((zfTrueLo : ℝ) / (DSCALE : ℝ)) * ((zfTrueLo : ℝ) / (DSCALE : ℝ)))) :=
      dDiv_mem (dAdd_mem ⟨le_rfl, le_rfl⟩ ⟨by simpa using hErr2b_nn, le_rfl⟩)
        (dMul_mem ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩)
        hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hT2rb_nn : (0 : ℝ) ≤ (dT2rb.hi : ℝ) / (DSCALE : ℝ) := by
      have hpos : (0 : ℝ) ≤ trapSumReal NQUAD (boxcarF2b (14 / 100)) := by
        unfold trapSumReal boxcarF2b
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (by
          norm_num) _)
      exact hpos.trans dT2rb_mem.2
    refine (div_le_div₀ (by linarith)
      hnum_le (mul_pos hZf_pos hZf_pos) (mul_le_mul hZf_lo hZf_lo hZf_pos.le
        (lt_of_lt_of_le hZf_pos hZf_lo).le)).trans hmem.2
  · have hrew : (fun w : ℝ => ‖boxcargC ((w : ℂ) + ((14 / 100 : ℝ) : ℂ) * Complex.I)‖ ^ 2) =
        fun w : ℝ => boxcarG2b (14 / 100) w / (boxcarZg * boxcarZg) := by
      funext w
      unfold boxcargC
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hZg_pos hZg_lo),
        div_pow, hreG w, sq]
    rw [hrew]
    have hdiv_avg : circleAvgReal (fun w => boxcarG2b (14 / 100) w / (boxcarZg * boxcarZg)) =
        circleAvgReal (boxcarG2b (14 / 100)) / (boxcarZg * boxcarZg) := by
      unfold circleAvgReal
      rw [intervalIntegral.integral_div]; ring
    rw [hdiv_avg]
    have hnum_le : circleAvgReal (boxcarG2b (14 / 100)) ≤
        (dT2sb.hi : ℝ) / (DSCALE : ℝ) + (dErr2b.hi : ℝ) / (DSCALE : ℝ) := by
      linarith [(abs_le.mp h2bG).1, dT2sb_mem.2]
    have hmem : dNg2Ub.Mem (((dT2sb.hi : ℝ) / (DSCALE : ℝ) + (dErr2b.hi : ℝ) / (DSCALE : ℝ)) /
        (((zgTrueLo : ℝ) / (DSCALE : ℝ)) * ((zgTrueLo : ℝ) / (DSCALE : ℝ)))) :=
      dDiv_mem (dAdd_mem ⟨le_rfl, le_rfl⟩ ⟨by simpa using hErr2b_nn, le_rfl⟩)
        (dMul_mem ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩)
        hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hT2sb_nn : (0 : ℝ) ≤ (dT2sb.hi : ℝ) / (DSCALE : ℝ) := by
      have hpos : (0 : ℝ) ≤ trapSumReal NQUAD (boxcarG2b (14 / 100)) := by
        unfold trapSumReal boxcarG2b
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (by
          norm_num) _)
      exact hpos.trans dT2sb_mem.2
    refine (div_le_div₀ (by linarith)
      hnum_le (mul_pos hZg_pos hZg_pos) (mul_le_mul hZg_lo hZg_lo hZg_pos.le
        (lt_of_lt_of_le hZg_pos hZg_lo).le)).trans hmem.2

/-- **Boxcar-10 Analytic Strip Nonvanishing Bound (Appendix A.4, eq. A.11):**
for every `z : ℂ` in `closedStrip (28 / 100)`, `‖boxcarQC z - 1‖ <= qErrS / DSCALE <= 43 / 100 <
1`. -/
theorem boxcar10_Q_strip_bound_exact {z : ℂ} (hz : z ∈ closedStrip (28 / 100 : ℝ)) :
    ‖boxcarQC z - 1‖ ≤ (qErrS : ℝ) / (DSCALE : ℝ) := by
  have hc := boxcar_strip_dyad_checks
  obtain ⟨hZf_lo, hZg_lo, _, _, _, _⟩ := boxcar_inner_log_errors
  obtain ⟨hnf2, hng2⟩ := boxcar_L2_strip_bounds
  have hZf_pos : 0 < boxcarZf := lt_of_lt_of_le (div_pos
    (Int.cast_pos.mpr hc.2.2.1) dscale_pos) hZf_lo
  have hZg_pos : 0 < boxcarZg := lt_of_lt_of_le (div_pos
    (Int.cast_pos.mpr hc.2.2.2.1) dscale_pos) hZg_lo
  have hf_mean : circleAvg (fun w : ℝ => boxcarfC (w : ℂ)) = 1 := by
    simp_rw [boxcarf_C_ofReal, circleAvg_ofReal]
    have h1 : circleAvgReal boxcarf = 1 := by
      unfold boxcarf circleAvgReal
      rw [intervalIntegral.integral_div, ← mul_div_assoc]
      change boxcarZf / boxcarZf = 1
      exact div_self hZf_pos.ne'
    rw [h1]; norm_num
  have hg_mean : circleAvg (fun w : ℝ => boxcargC (w : ℂ)) = 1 := by
    simp_rw [boxcarg_C_ofReal, circleAvg_ofReal]
    have h1 : circleAvgReal boxcarg = 1 := by
      unfold boxcarg circleAvgReal
      rw [intervalIntegral.integral_div, ← mul_div_assoc]
      change boxcarZg / boxcarZg = 1
      exact div_self hZg_pos.ne'
    rw [h1]; norm_num
  have hQ := split_contour_Q_bound (β := 14 / 100) (z := z) (by norm_num)
    boxcarf_C_ofReal boxcarg_C_ofReal boxcarf_C_per boxcarg_C_per boxcarf_C_diff boxcarg_C_diff
    hf_mean hg_mean hnf2 hng2 (by change |z.im| ≤ 28 / 100 at hz; linarith)
  refine hQ.trans ?_
  have hprod_mem : dQProd.Mem (((dNf2Ub.hi : ℝ) / (DSCALE : ℝ) - 1) *
    ((dNg2Ub.hi : ℝ) / (DSCALE : ℝ) - 1)) :=
    dMul_mem (dSub_mem ⟨le_rfl, le_rfl⟩ dOne_mem) (dSub_mem ⟨le_rfl, le_rfl⟩ dOne_mem)
  exact (Real.sqrt_le_sqrt hprod_mem.2).trans
    (dSqrtUb_sound hc.2.2.2.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.2.2.2.1)

theorem boxcar10_Q_strip_bound {z : ℂ} (hz : z ∈ closedStrip (28 / 100 : ℝ)) :
    ‖boxcarQC z - 1‖ ≤ 43 / 100 := by
  refine (boxcar10_Q_strip_bound_exact hz).trans ?_
  have h := boxcar_strip_dyad_checks.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [div_le_div_iff₀ dscale_pos (by norm_num)]
  exact_mod_cast h

/-- Analytic strip bound for `boxcarBC` on `closedStrip (28 / 100)` (Appendix A.4, eq. A.12). -/
lemma boxcar10_B_strip_bound {z : ℂ} (hz : z ∈ closedStrip (28 / 100 : ℝ)) :
    ‖boxcarBC z‖ ≤ (dBStripUb.hi : ℝ) / (DSCALE : ℝ) := by
  have hc := boxcar_strip_dyad_checks
  obtain ⟨hnf2, hng2⟩ := boxcar_L2_strip_bounds
  obtain ⟨_, _, heZf, heZg, _, _⟩ := boxcar_inner_log_errors
  have hlog := dLogZ_vals_mem
  have hQ_lb : (qLoStrip : ℝ) / (DSCALE : ℝ) ≤ ‖boxcarQC z‖ := by
    have h1 := boxcar10_Q_strip_bound_exact hz
    have h2 : 1 - ‖boxcarQC z‖ ≤ ‖boxcarQC z - 1‖ := by
      have := norm_sub_norm_le (1 : ℂ) (boxcarQC z)
      rw [norm_one, norm_sub_rev] at this; exact this
    unfold qLoStrip; push_cast; rw [sub_div, div_self dscale_pos.ne']; linarith
  have hQlo_pos : 0 < (qLoStrip : ℝ) / (DSCALE : ℝ) :=
    div_pos (Int.cast_pos.mpr hc.2.2.2.2.2.2.2.2.1) dscale_pos
  set R_b := ∑ j : Fin 10, (|(boxcarRCoeff j.1 : ℝ)| / 1000) * Real.cosh (((j.1 + 1 : ℕ) : ℝ) *
    (14 / 100 : ℝ))
  set S_b := ∑ j : Fin 10, (|(boxcarSCoeff j.1 : ℝ)| / 1000) * Real.cosh (((j.1 + 1 : ℕ) : ℝ) *
    (14 / 100 : ℝ))
  set C₀ := Real.logb 2 boxcarZf + Real.logb 2 boxcarZg
  have hQB := split_contour_QB_bound (β := 14 / 100) (R_b := R_b) (S_b := S_b) (C₀ := C₀) (z := z)
    (by norm_num) (Finset.sum_nonneg fun j _ => by positivity) (Finset.sum_nonneg fun j _ => by
      positivity)
    boxcarf_C_ofReal boxcarg_C_ofReal boxcarf_C_per boxcarg_C_per boxcarR_C_per boxcarS_C_per
    boxcarf_C_diff boxcarg_C_diff boxcarR_C_diff boxcarS_C_diff
    (fun ζ hζ => norm_boxcarR_C_strip ζ hζ) (fun ζ hζ => norm_boxcarS_C_strip ζ hζ)
    hnf2 hng2 (by change |z.im| ≤ 28 / 100 at hz; linarith)
  have hsqrt : Real.sqrt (((dNf2Ub.hi : ℝ) / (DSCALE : ℝ)) * ((dNg2Ub.hi : ℝ) / (DSCALE : ℝ))) ≤
      (nfngS : ℝ) / (DSCALE : ℝ) := by
    have hprod_mem := dMul_mem (I := ⟨dNf2Ub.hi, dNf2Ub.hi⟩) (J := ⟨dNg2Ub.hi, dNg2Ub.hi⟩)
      ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
    exact (Real.sqrt_le_sqrt hprod_mem.2).trans
      (dSqrtUb_sound hc.2.2.2.2.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.2.2.2.2.1)
  have hC0_le : |C₀| ≤ ((dAbsHi dLogZfVal + dELogZf.hi + (dAbsHi dLogZgVal + dELogZg.hi) : ℤ) : ℝ) /
      (DSCALE : ℝ) := by
    have h1 : |Real.logb 2 boxcarZf| ≤ (dAbsHi dLogZfVal : ℝ) / (DSCALE : ℝ) +
      (dELogZf.hi : ℝ) / (DSCALE : ℝ) := by
      have ha := abs_sub_abs_le_abs_sub (Real.logb 2 boxcarZf) (Real.logb 2
        (trapSumReal NQUAD boxcarF))
      linarith [dAbsHi_ge hlog.1]
    have h2 : |Real.logb 2 boxcarZg| ≤ (dAbsHi dLogZgVal : ℝ) / (DSCALE : ℝ) +
      (dELogZg.hi : ℝ) / (DSCALE : ℝ) := by
      have ha := abs_sub_abs_le_abs_sub (Real.logb 2 boxcarZg) (Real.logb 2
        (trapSumReal NQUAD boxcarG))
      linarith [dAbsHi_ge hlog.2.1]
    have h3 : |C₀| ≤ |Real.logb 2 boxcarZf| + |Real.logb 2 boxcarZg| := abs_add_le _ _
    push_cast; simp only [add_div]; linarith
  have hQBUb_ge : Real.sqrt (((dNf2Ub.hi : ℝ) / (DSCALE : ℝ)) * ((dNg2Ub.hi : ℝ) / (DSCALE : ℝ))) *
      (R_b + S_b + |C₀|) ≤ (dQBUb.hi : ℝ) / (DSCALE : ℝ) := by
    set S_ub := R_b + S_b + ((dAbsHi dLogZfVal + dELogZf.hi + (dAbsHi dLogZgVal +
      dELogZg.hi) : ℤ) : ℝ) / (DSCALE : ℝ)
    have hS_mem : (dAdd (dAdd dRB dSB)
        ⟨dAbsHi dLogZfVal + dELogZf.hi + (dAbsHi dLogZgVal + dELogZg.hi),
         dAbsHi dLogZfVal + dELogZf.hi + (dAbsHi dLogZgVal + dELogZg.hi)⟩).Mem S_ub :=
      dAdd_mem (dAdd_mem dRB_mem dSB_mem) ⟨le_rfl, le_rfl⟩
    have hprod_mem : dQBUb.Mem (((nfngS : ℝ) / (DSCALE : ℝ)) * S_ub) :=
      dMul_mem ⟨le_rfl, le_rfl⟩ hS_mem
    have hnn1 : 0 ≤ R_b + S_b + |C₀| := add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => by
      positivity)
      (Finset.sum_nonneg fun _ _ => by positivity)) (abs_nonneg _)
    have hnn2 : 0 ≤ (nfngS : ℝ) / (DSCALE : ℝ) :=
      div_nonneg (by exact_mod_cast hc.2.2.2.2.2.2.2.2.2.2.1) dscale_pos.le
    exact (mul_le_mul hsqrt (by dsimp only [S_ub]; linarith) hnn1 hnn2).trans hprod_mem.2
  have hQBUb_le : (dQBUb.lo : ℝ) / (DSCALE : ℝ) ≤ (dQBUb.hi : ℝ) / (DSCALE : ℝ) := by
    have hS_mem := dAdd_mem (dAdd_mem dRB_mem dSB_mem) (⟨le_rfl,
      le_rfl⟩ : (⟨dAbsHi dLogZfVal + dELogZf.hi + (dAbsHi dLogZgVal + dELogZg.hi),
      dAbsHi dLogZfVal + dELogZf.hi + (dAbsHi dLogZgVal + dELogZg.hi)⟩ : Dyad).Mem _)
    have hprod_mem : dQBUb.Mem _ := dMul_mem ⟨le_rfl, le_rfl⟩ hS_mem
    exact hprod_mem.1.trans hprod_mem.2
  have hdiv_mem : dBStripUb.Mem (((dQBUb.hi : ℝ) / (DSCALE : ℝ)) / ((qLoStrip : ℝ) /
    (DSCALE : ℝ))) :=
    dDiv_mem ⟨hQBUb_le, le_rfl⟩ ⟨le_rfl, le_rfl⟩ hc.2.2.2.2.2.2.2.2.1
  unfold boxcarBC
  rw [norm_div]
  exact (div_le_div₀ ((norm_nonneg _).trans (hQB.trans hQBUb_ge))
    (hQB.trans hQBUb_ge) hQlo_pos hQ_lb).trans
    hdiv_mem.2

/-- General outer-strip + trapezoid moment bound for Boxcar-10 (shared proof for Cert B & Cert A!).
-/
private lemma boxcar_outer_moment_general
    {c1 c2 Delta a coeffB : ℝ} {c1D c2D deltaD aD coeffBD euD eavuD fac1D fac2D exp1D exp2D outErrD
      : Dyad}
    {maxExpS : ℤ}
    (hc1_nn : 0 ≤ c1) (hc2_nn : 0 ≤ c2) (ha_nn : 0 ≤ a)
    (hcoeffB_eq : coeffB = |a * (2 - boxcarKappa) - (boxcarKappa - 1)|)
    (hc1M : c1D.Mem c1) (hc2M : c2D.Mem c2) (hdeltaM : deltaD.Mem Delta)
    (haM : aD.Mem a) (hcbM : coeffBD.Mem coeffB)
    (heu_def : euD = dAdd (dAdd dEL (dMul (dSub dKappa dOne) dEB)) dEH)
    (heavu_def : eavuD = dAdd (dAdd (dMul (dAdd dOne (dScaleInt 2 aD)) dEL) (dMul coeffBD dEB))
      (dMul (dAdd dOne aD) dEH))
    (hfac1_def : fac1D = dPow2 2 (dMul c1D euD))
    (hfac2_def : fac2D = dPow2 2 (dMul c2D eavuD))
    (hexp1_def : exp1D = dMul c1D (dAdd (dAdd deltaD dNegReLUb)
      (dAdd (dMul (dSub dKappa dOne) dBStripUb) ⟨hTrueUb, hTrueUb⟩)))
    (hexp2_def : exp2D = dMul c2D (dAdd (dAdd (dMul (dAdd dOne (dScaleInt 2 aD)) dNegReLUb)
      (dMul coeffBD dBStripUb)) (dMul (dAdd dOne aD) ⟨hTrueUb, hTrueUb⟩)))
    (hmax_def : maxExpS = max exp1D.hi exp2D.hi)
    (hout_def : outErrD = dDiv (dScaleInt 2 (dMul dM2StripUb (dPow2 8 ⟨maxExpS,
      maxExpS⟩))) dDenomOut)
    (hb_f1_lo : |(dMul (dMul c1D euD) dLn2).lo| * 4 ≤ (2 ^ 2 : ℤ) * DSCALE)
    (hb_f1_hi : |(dMul (dMul c1D euD) dLn2).hi| * 4 ≤ (2 ^ 2 : ℤ) * DSCALE)
    (hb_f2_lo : |(dMul (dMul c2D eavuD) dLn2).lo| * 4 ≤ (2 ^ 2 : ℤ) * DSCALE)
    (hb_f2_hi : |(dMul (dMul c2D eavuD) dLn2).hi| * 4 ≤ (2 ^ 2 : ℤ) * DSCALE)
    (hb_ms_lo : |(dMul ⟨maxExpS, maxExpS⟩ dLn2).lo| * 4 ≤ (2 ^ 8 : ℤ) * DSCALE)
    (hb_ms_hi : |(dMul ⟨maxExpS, maxExpS⟩ dLn2).hi| * 4 ≤ (2 ^ 8 : ℤ) * DSCALE)
    (hb_nodes : ∀ j : Fin 48,
      |(dMul (dMul c1D (dSub deltaD (uHatFn j.1))) dLn2).lo| * 4 ≤ (2 ^ 6 : ℤ) * DSCALE ∧
      |(dMul (dMul c1D (dSub deltaD (uHatFn j.1))) dLn2).hi| * 4 ≤ (2 ^ 6 : ℤ) * DSCALE ∧
      |(dMul (dMul c2D (dSub (dMul aD (vHatFn j.1)) (uHatFn j.1))) dLn2).lo| * 4 ≤
        (2 ^ 6 : ℤ) * DSCALE ∧
      |(dMul (dMul c2D (dSub (dMul aD (vHatFn j.1)) (uHatFn j.1))) dLn2).hi| * 4 ≤
        (2 ^ 6 : ℤ) * DSCALE) :
    circleAvgReal (fun x => boxcarM2 x * (2 : ℝ) ^ (c1 * (Delta - boxcarU x))) ≤
      ((dAdd (dMul (dOuterSumX c1D deltaD) fac1D) ⟨0, outErrD.hi⟩).hi : ℝ) / (DSCALE : ℝ) ∧
    circleAvgReal (fun x => boxcarM2 x * (2 : ℝ) ^ (c2 * (a * boxcarV x - boxcarU x))) ≤
      ((dAdd (dMul (dOuterSumXp c2D aD) fac2D) ⟨0, outErrD.hi⟩).hi : ℝ) / (DSCALE : ℝ) := by
  have hc := boxcar_strip_dyad_checks
  obtain ⟨hZf_lo, hZg_lo, _, _, heH, hLB⟩ := boxcar_inner_log_errors
  have hZf_pos : 0 < boxcarZf := lt_of_lt_of_le (div_pos
    (Int.cast_pos.mpr hc.2.2.1) dscale_pos) hZf_lo
  have hZg_pos : 0 < boxcarZg := lt_of_lt_of_le (div_pos
    (Int.cast_pos.mpr hc.2.2.2.1) dscale_pos) hZg_lo
  -- 1. Holomorphicity, periodicity, real-restriction & strip bound of `X1_C`, `X2_C` on
  -- `closedStrip (28/100)`:
  set X1_C : ℂ → ℂ := fun z =>
    (2 + 2 * Complex.cos z) * Complex.exp ((c1 : ℂ) * ((Delta : ℂ) - boxcarUC z) *
      (Real.log 2 : ℂ))
  set X2_C : ℂ → ℂ := fun z =>
    (2 + 2 * Complex.cos z) * Complex.exp ((c2 : ℂ) * ((a : ℂ) * boxcarVC z - boxcarUC z) *
      (Real.log 2 : ℂ))
  have hQ_slit : ∀ z ∈ closedStrip (28 / 100 : ℝ), boxcarQC z ∈ Complex.slitPlane := fun z hz => by
    left
    have hq := boxcar10_Q_strip_bound hz
    have hre : |(boxcarQC z).re - 1| ≤ 43 / 100 := by
      have := Complex.abs_re_le_norm (boxcarQC z - 1)
      simpa using this.trans hq
    linarith [(abs_le.mp hre).1]
  have hQ_ne : ∀ z ∈ closedStrip (28 / 100 : ℝ), boxcarQC z ≠ 0 := fun z hz h0 => by
    have hs := hQ_slit z hz; rw [h0] at hs; simp [Complex.slitPlane] at hs
  have hL_diff : DifferentiableOn ℂ boxcarLC (closedStrip (28 / 100 : ℝ)) := fun z hz =>
    (((Complex.differentiableAt_log (hQ_slit z hz)).comp z
      (boxcarQ_C_diff z)).div_const _).differentiableWithinAt
  have hB_diff : DifferentiableOn ℂ boxcarBC (closedStrip (28 / 100 : ℝ)) := fun z hz =>
    ((boxcarQB_num_diff _ z).div (boxcarQ_C_diff z) (hQ_ne z hz)).differentiableWithinAt
  have hU_diff : DifferentiableOn ℂ boxcarUC (closedStrip (28 / 100 : ℝ)) :=
    (hL_diff.add ((differentiableOn_const _).mul hB_diff)).sub (differentiableOn_const _)
  have hV_diff : DifferentiableOn ℂ boxcarVC (closedStrip (28 / 100 : ℝ)) :=
    (((differentiableOn_const _).mul hB_diff).sub ((differentiableOn_const _).mul hL_diff)).add
      (differentiableOn_const _)
  have hX1_diff : DifferentiableOn ℂ X1_C (closedStrip (28 / 100 : ℝ)) :=
    ((differentiableOn_const _).add ((differentiableOn_const _).mul
      Complex.differentiable_cos.differentiableOn)).mul
      (Complex.differentiable_exp.comp_differentiableOn
        (((differentiableOn_const _).mul ((differentiableOn_const _).sub hU_diff)).mul
          (differentiableOn_const _)))
  have hX2_diff : DifferentiableOn ℂ X2_C (closedStrip (28 / 100 : ℝ)) :=
    ((differentiableOn_const _).add ((differentiableOn_const _).mul
      Complex.differentiable_cos.differentiableOn)).mul
      (Complex.differentiable_exp.comp_differentiableOn
        (((differentiableOn_const _).mul (((differentiableOn_const _).mul hV_diff).sub hU_diff)).mul
          (differentiableOn_const _)))
  -- Real restriction of `boxcarQC`, `boxcarLC`, `boxcarBC`, `boxcarUC`, `boxcarVC`:
  have hQ_ofReal : ∀ x : ℝ, boxcarQC (x : ℂ) = (boxcarQ x : ℂ) := fun x => by
    unfold boxcarQC boxcarQ boxcarP
    have hfun : (fun w : ℝ => boxcarfC ((x : ℂ) + (w : ℂ)) * boxcargC (w : ℂ)) =
        fun w : ℝ => (((boxcarF (x + w) * boxcarG w) / (boxcarZf * boxcarZg) : ℝ) : ℂ) := by
      funext w
      rw [← Complex.ofReal_add, boxcarf_C_ofReal, boxcarg_C_ofReal]
      unfold boxcarf boxcarg; push_cast; ring
    rw [hfun, circleAvg_ofReal]
    unfold circleAvgReal; rw [intervalIntegral.integral_div]; push_cast; ring
  have hQ_pos_real : ∀ x : ℝ, 0 < boxcarQ x := fun x => by
    have hmem : (x : ℂ) ∈ closedStrip (28 / 100 : ℝ) := by simp [closedStrip]; norm_num
    have hre := hQ_slit (x : ℂ) hmem
    rw [hQ_ofReal x] at hre
    simpa [Complex.slitPlane] using hre
  have hP_pos_real : ∀ x : ℝ, 0 < boxcarP x := fun x => by
    have h1 := hQ_pos_real x; unfold boxcarQ at h1
    exact (div_pos_iff_of_pos_right (mul_pos hZf_pos hZg_pos)).mp h1
  have hL_ofReal : ∀ x : ℝ, boxcarLC (x : ℂ) = (boxcarL x : ℂ) := fun x => by
    unfold boxcarLC boxcarL
    rw [hQ_ofReal x, ← Complex.ofReal_log (hQ_pos_real x).le, ← Complex.ofReal_div]
    congr 1
    unfold boxcarQ
    rw [Real.logb, Real.logb, Real.logb, Real.log_div (hP_pos_real x).ne'
      (mul_pos hZf_pos hZg_pos).ne',
      Real.log_mul hZf_pos.ne' hZg_pos.ne']
    ring
  have hB_ofReal : ∀ x : ℝ, boxcarBC (x : ℂ) = (boxcarB x : ℂ) := fun x => by
    unfold boxcarBC boxcarB
    have hfun : (fun w : ℝ => boxcarfC ((x : ℂ) + (w : ℂ)) * boxcargC (w : ℂ) *
        (boxcarRC ((x : ℂ) + (w : ℂ)) + boxcarSC (w : ℂ) -
          ((Real.logb 2 boxcarZf + Real.logb 2 boxcarZg : ℝ) : ℂ))) =
        fun w : ℝ => (((boxcarF (x + w) * boxcarG w * (boxcarR (x + w) + boxcarS w) -
          (Real.logb 2 boxcarZf + Real.logb 2 boxcarZg) * (boxcarF (x + w) * boxcarG w)) /
          (boxcarZf * boxcarZg) : ℝ) : ℂ) := by
      funext w
      rw [← Complex.ofReal_add, boxcarf_C_ofReal, boxcarg_C_ofReal, boxcarR_C_ofReal,
        boxcarS_C_ofReal]
      unfold boxcarf boxcarg; push_cast; ring
    rw [hfun, circleAvg_ofReal, hQ_ofReal x, ← Complex.ofReal_div]
    congr 1
    unfold boxcarQ boxcarY boxcarP circleAvgReal
    have hcont1 : Continuous (fun w : ℝ => boxcarF (x + w) * boxcarG w * (boxcarR (x + w) +
      boxcarS w)) := by
      have h1 : Continuous (fun w : ℝ => boxcarFC ((x : ℂ) + (w : ℂ)) * boxcarGC (w : ℂ) *
          (boxcarRC ((x : ℂ) + (w : ℂ)) + boxcarSC (w : ℂ))) :=
        ((boxcarF_C_diff.continuous.comp (continuous_const.add Complex.continuous_ofReal)).mul
          (boxcarG_C_diff.continuous.comp Complex.continuous_ofReal)).mul
          ((boxcarR_C_diff.continuous.comp (continuous_const.add Complex.continuous_ofReal)).add
            (boxcarS_C_diff.continuous.comp Complex.continuous_ofReal))
      have heq : (fun w : ℝ => boxcarF (x + w) * boxcarG w * (boxcarR (x + w) + boxcarS w)) =
          fun w : ℝ => (boxcarFC ((x : ℂ) + (w : ℂ)) * boxcarGC (w : ℂ) *
            (boxcarRC ((x : ℂ) + (w : ℂ)) + boxcarSC (w : ℂ))).re := by
        funext w
        rw [← Complex.ofReal_add, boxcarF_C_ofReal, boxcarG_C_ofReal, boxcarR_C_ofReal,
          boxcarS_C_ofReal]
        rw [← Complex.ofReal_add, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [heq]; exact Complex.continuous_re.comp h1
    have hcont2 : Continuous (fun w : ℝ => boxcarF (x + w) * boxcarG w) := by
      have h1 : Continuous (fun w : ℝ => boxcarFC ((x : ℂ) + (w : ℂ)) * boxcarGC (w : ℂ)) :=
        (boxcarF_C_diff.continuous.comp (continuous_const.add Complex.continuous_ofReal)).mul
          (boxcarG_C_diff.continuous.comp Complex.continuous_ofReal)
      have heq : (fun w : ℝ => boxcarF (x + w) * boxcarG w) =
          fun w : ℝ => (boxcarFC ((x : ℂ) + (w : ℂ)) * boxcarGC (w : ℂ)).re := by
        funext w
        rw [← Complex.ofReal_add, boxcarF_C_ofReal, boxcarG_C_ofReal, ← Complex.ofReal_mul,
          Complex.ofReal_re]
      rw [heq]; exact Complex.continuous_re.comp h1
    rw [intervalIntegral.integral_div, intervalIntegral.integral_sub (hcont1.intervalIntegrable _ _)
      ((hcont2.const_mul _).intervalIntegrable _ _), intervalIntegral.integral_const_mul]
    have hPne : (2 * Real.pi)⁻¹ * (∫ w in (0 : ℝ)..(2 * Real.pi),
      boxcarF (x + w) * boxcarG w) ≠ 0 :=
      (hP_pos_real x).ne'
    have hIntNe : (∫ w in (0 : ℝ)..(2 * Real.pi), boxcarF (x + w) * boxcarG w) ≠ 0 :=
      right_ne_zero_of_mul hPne
    have hZne : boxcarZf * boxcarZg ≠ 0 := (mul_pos hZf_pos hZg_pos).ne'
    have h2piNe : (2 * Real.pi : ℝ) ≠ 0 := two_pi_pos.ne'
    field_simp [hIntNe, hZne, h2piNe]
  have hU_ofReal : ∀ x : ℝ, boxcarUC (x : ℂ) = (boxcarU x : ℂ) := fun x => by
    unfold boxcarUC boxcarU; rw [hL_ofReal, hB_ofReal]; push_cast; rfl
  have hV_ofReal : ∀ x : ℝ, boxcarVC (x : ℂ) = (boxcarV x : ℂ) := fun x => by
    unfold boxcarVC boxcarV; rw [hL_ofReal, hB_ofReal]; push_cast; rfl
  have hX1_ofReal : ∀ x : ℝ, X1_C (x : ℂ) = ((boxcarM2 x * (2 : ℝ) ^ (c1 * (Delta -
    boxcarU x)) : ℝ) : ℂ) := fun x => by
    dsimp only [X1_C]; unfold boxcarM2
    rw [hU_ofReal x, ← Complex.ofReal_sub, ← Complex.ofReal_mul, real_two_rpow_eq_cexp,
      ← Complex.ofReal_cos]
    push_cast; rfl
  have hX2_ofReal : ∀ x : ℝ, X2_C (x : ℂ) = ((boxcarM2 x * (2 : ℝ) ^ (c2 * (a * boxcarV x -
    boxcarU x)) : ℝ) : ℂ) := fun x => by
    dsimp only [X2_C]; unfold boxcarM2
    rw [hU_ofReal x, hV_ofReal x, ← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
      real_two_rpow_eq_cexp, ← Complex.ofReal_cos]
    push_cast; rfl
  have hB_per : ∀ z : ℂ, boxcarBC (z + (2 * Real.pi : ℝ)) = boxcarBC z := fun z => by
    unfold boxcarBC
    rw [boxcarQ_C_per]
    congr 2; funext w
    rw [show z + (2 * Real.pi : ℝ) + (w : ℂ) = (z + (w : ℂ)) + (2 * Real.pi : ℝ) by ring,
      boxcarf_C_per, boxcarR_C_per]
  have hX1_per : ∀ z : ℂ, X1_C (z + (2 * Real.pi : ℝ)) = X1_C z := fun z => by
    dsimp only [X1_C]; unfold boxcarUC boxcarLC
    have hcos : Complex.cos (z + ((2 * Real.pi : ℝ) : ℂ)) = Complex.cos z := by
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.cos_add_two_pi]
    rw [hcos, boxcarQ_C_per, hB_per]
  have hX2_per : ∀ z : ℂ, X2_C (z + (2 * Real.pi : ℝ)) = X2_C z := fun z => by
    dsimp only [X2_C]; unfold boxcarUC boxcarVC boxcarLC
    have hcos : Complex.cos (z + ((2 * Real.pi : ℝ) : ℂ)) = Complex.cos z := by
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.cos_add_two_pi]
    rw [hcos, boxcarQ_C_per, hB_per]
  -- Strip upper bound `B0_out` on `closedStrip (28/100)`:
  have hM2_mem : dM2StripUb.Mem (2 + 2 * Real.cosh (28 / 100 : ℝ)) := by
    unfold dM2StripUb
    have hrat : (dOfRat 28 100).Mem (28 / 100 : ℝ) := by
      simpa using dOfRat_mem (p := 28) (q := 100) (by norm_num)
    exact dAdd_mem (by simpa using dOfInt_mem 2)
      (by simpa using dScaleInt_mem 2 (dCosh_mem hrat
        hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))
  have hB0_mem : (dMul dM2StripUb (dPow2 8 ⟨maxExpS, maxExpS⟩)).Mem
      ((2 + 2 * Real.cosh (28 / 100 : ℝ)) * (2 : ℝ) ^ ((maxExpS : ℝ) / (DSCALE : ℝ))) :=
    dMul_mem hM2_mem (dPow2_mem ⟨le_rfl, le_rfl⟩ hb_ms_lo hb_ms_hi)
  have houtErr_mem : outErrD.Mem
      (2 * ((2 + 2 * Real.cosh (28 / 100 : ℝ)) * (2 : ℝ) ^ ((maxExpS : ℝ) / (DSCALE : ℝ))) /
        (Real.exp ((NQUAD : ℝ) * (28 / 100 : ℝ)) - 1)) := by
    rw [hout_def]
    exact dDiv_mem (by simpa using dScaleInt_mem 2 hB0_mem) dDenomOut_mem hc.2.1
  have hnegReL_ub : ∀ z ∈ closedStrip (28 / 100 : ℝ),
      -(boxcarLC z).re ≤ (dNegReLUb.hi : ℝ) / (DSCALE : ℝ) := by
    intro z hz
    have hQ_lb : (qLoStrip : ℝ) / (DSCALE : ℝ) ≤ ‖boxcarQC z‖ := by
      have h1 := boxcar10_Q_strip_bound_exact hz
      have h2 := norm_sub_norm_le (1 : ℂ) (boxcarQC z)
      rw [norm_one, norm_sub_rev] at h2
      unfold qLoStrip; push_cast; rw [sub_div, div_self dscale_pos.ne']; linarith
    have hQlo_pos : 0 < (qLoStrip : ℝ) / (DSCALE : ℝ) :=
      div_pos (Int.cast_pos.mpr hc.2.2.2.2.2.2.2.2.1) dscale_pos
    have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hreL : (boxcarLC z).re = Real.logb 2 ‖boxcarQC z‖ := by
      unfold boxcarLC
      rw [Complex.div_ofReal_re, Complex.log_re, Real.logb]
    rw [hreL]
    have hlog_le : -Real.logb 2 ‖boxcarQC z‖ ≤ -Real.logb 2 ((qLoStrip : ℝ) / (DSCALE : ℝ)) := by
      rw [neg_le_neg_iff, Real.logb, Real.logb]
      exact div_le_div_of_nonneg_right (Real.log_le_log hQlo_pos hQ_lb) hln2_pos.le
    have hmem : dNegReLUb.Mem (-Real.logb 2 ((qLoStrip : ℝ) / (DSCALE : ℝ))) :=
      dNeg_mem (dLog2_mem ⟨le_rfl, le_rfl⟩ hc.2.2.2.2.2.2.2.2.1)
    exact hlog_le.trans hmem.2
  have hH_ub : boxcarH ≤ (hTrueUb : ℝ) / (DSCALE : ℝ) := by
    have h1 := (abs_le.mp heH).2
    have h2 := dLogZ_vals_mem.2.2.2.2.2
    unfold hTrueUb; push_cast; rw [add_div]; linarith
  have hB_re_ub : ∀ z ∈ closedStrip (28 / 100 : ℝ),
      |(boxcarBC z).re| ≤ (dBStripUb.hi : ℝ) / (DSCALE : ℝ) := fun z hz =>
    (Complex.abs_re_le_norm _).trans (boxcar10_B_strip_bound hz)
  have hM2_strip : ∀ z ∈ closedStrip (28 / 100 : ℝ),
      ‖(2 : ℂ) + 2 * Complex.cos z‖ ≤ 2 + 2 * Real.cosh (28 / 100 : ℝ) := fun z hz => by
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_ofNat, norm_mul, Complex.norm_ofNat]
    have hcos := norm_cos_mul_le_cosh 1 z hz
    simp only [Nat.cast_one, one_mul] at hcos
    linarith
  have hNegReL_le : (dNegReLUb.lo : ℝ) / (DSCALE : ℝ) ≤ (dNegReLUb.hi : ℝ) / (DSCALE : ℝ) := by
    have hm : dNegReLUb.Mem (-Real.logb 2 ((qLoStrip : ℝ) / (DSCALE : ℝ))) :=
      dNeg_mem (dLog2_mem ⟨le_rfl, le_rfl⟩ hc.2.2.2.2.2.2.2.2.1)
    exact hm.1.trans hm.2
  have hBStrip_le : (dBStripUb.lo : ℝ) / (DSCALE : ℝ) ≤ (dBStripUb.hi : ℝ) / (DSCALE : ℝ) := by
    have hm : dBStripUb.Mem (((nfngS : ℝ) / (DSCALE : ℝ) *
        ((∑ j : Fin 10, (|(boxcarRCoeff j.1 : ℝ)| / 1000) * Real.cosh (((j.1 + 1 : ℕ) : ℝ) *
          (14 / 100 : ℝ))) +
         (∑ j : Fin 10, (|(boxcarSCoeff j.1 : ℝ)| / 1000) * Real.cosh (((j.1 + 1 : ℕ) : ℝ) *
           (14 / 100 : ℝ))) +
         ((dAbsHi dLogZfVal + dELogZf.hi + (dAbsHi dLogZgVal +
           dELogZg.hi) : ℤ) : ℝ) / (DSCALE : ℝ))) /
        ((qLoStrip : ℝ) / (DSCALE : ℝ))) :=
      dDiv_mem (dMul_mem ⟨le_rfl, le_rfl⟩ (dAdd_mem (dAdd_mem dRB_mem dSB_mem) ⟨le_rfl, le_rfl⟩))
        ⟨le_rfl, le_rfl⟩ hc.2.2.2.2.2.2.2.2.1
    exact hm.1.trans hm.2
  have hX1_bd : ∀ z ∈ closedStrip (28 / 100 : ℝ),
      ‖X1_C z‖ ≤ (2 + 2 * Real.cosh (28 / 100 : ℝ)) * (2 : ℝ) ^ ((maxExpS : ℝ) / (DSCALE : ℝ)) := by
    intro z hz
    dsimp only [X1_C]
    rw [norm_mul, Complex.norm_exp, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    refine mul_le_mul (hM2_strip z hz) (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _)
      (by linarith [Real.cosh_pos (28 / 100 : ℝ)])
    have hre : (((c1 : ℂ) * ((Delta : ℂ) - boxcarUC z) * (Real.log 2 : ℂ))).re =
        Real.log 2 * (c1 * (Delta - (boxcarLC z).re - (boxcarKappa - 1) * (boxcarBC z).re +
          boxcarH)) := by
      unfold boxcarUC
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
        Complex.add_re, Complex.sub_im, Complex.add_im]
      ring
    rw [hre]
    refine mul_le_mul_of_nonneg_left ?_ (Real.log_pos (by norm_num)).le
    have hB_le := (abs_le.mp (hB_re_ub z hz)).1
    have hexp_le : c1 * (Delta - (boxcarLC z).re - (boxcarKappa - 1) * (boxcarBC z).re +
      boxcarH) ≤
        c1 * ((Delta + (dNegReLUb.hi : ℝ) / (DSCALE : ℝ)) +
          ((boxcarKappa - 1) * ((dBStripUb.hi : ℝ) / (DSCALE : ℝ)) +
            (hTrueUb : ℝ) / (DSCALE : ℝ))) := by
      refine mul_le_mul_of_nonneg_left ?_ hc1_nn
      have hk1 : 0 ≤ boxcarKappa - 1 := by unfold boxcarKappa; norm_num
      have h1 := hnegReL_ub z hz
      have h2 : -(boxcarKappa - 1) * (boxcarBC z).re ≤
        (boxcarKappa - 1) * ((dBStripUb.hi : ℝ) / (DSCALE : ℝ)) := by
        have h3 : -(boxcarBC z).re ≤ (dBStripUb.hi : ℝ) / (DSCALE : ℝ) := by linarith
        have h4 := mul_le_mul_of_nonneg_left h3 hk1
        linarith
      linarith
    have hexp1_mem : exp1D.Mem (c1 * ((Delta + (dNegReLUb.hi : ℝ) / (DSCALE : ℝ)) +
        ((boxcarKappa - 1) * ((dBStripUb.hi : ℝ) / (DSCALE : ℝ)) +
          (hTrueUb : ℝ) / (DSCALE : ℝ)))) := by
      rw [hexp1_def]
      exact dMul_mem hc1M (dAdd_mem (dAdd_mem hdeltaM ⟨hNegReL_le, le_rfl⟩)
        (dAdd_mem (dMul_mem (dSub_mem dKappa_mem dOne_mem) ⟨hBStrip_le, le_rfl⟩) ⟨le_rfl, le_rfl⟩))
    refine (hexp_le.trans hexp1_mem.2).trans ?_
    rw [hmax_def]
    exact div_le_div_of_nonneg_right (Int.cast_le.mpr (le_max_left _ _)) dscale_pos.le
  have hX2_bd : ∀ z ∈ closedStrip (28 / 100 : ℝ),
      ‖X2_C z‖ ≤ (2 + 2 * Real.cosh (28 / 100 : ℝ)) * (2 : ℝ) ^ ((maxExpS : ℝ) / (DSCALE : ℝ)) := by
    intro z hz
    dsimp only [X2_C]
    rw [norm_mul, Complex.norm_exp, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    refine mul_le_mul (hM2_strip z hz) (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _)
      (by linarith [Real.cosh_pos (28 / 100 : ℝ)])
    have hre : (((c2 : ℂ) * ((a : ℂ) * boxcarVC z - boxcarUC z) * (Real.log 2 : ℂ))).re =
        Real.log 2 * (c2 * ((1 + 2 * a) * (-(boxcarLC z).re) +
          (a * (2 - boxcarKappa) - (boxcarKappa - 1)) * (boxcarBC z).re + (1 + a) * boxcarH)) := by
      unfold boxcarUC boxcarVC
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
        Complex.add_re, Complex.sub_im, Complex.add_im, Complex.re_ofNat, Complex.im_ofNat]
      ring
    rw [hre]
    refine mul_le_mul_of_nonneg_left ?_ (Real.log_pos (by norm_num)).le
    have hB_term : (a * (2 - boxcarKappa) - (boxcarKappa - 1)) * (boxcarBC z).re ≤
        coeffB * ((dBStripUb.hi : ℝ) / (DSCALE : ℝ)) := by
      rw [hcoeffB_eq]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hB_re_ub z hz) (abs_nonneg _)
    have hexp_le : c2 * ((1 + 2 * a) * (-(boxcarLC z).re) +
          (a * (2 - boxcarKappa) - (boxcarKappa - 1)) * (boxcarBC z).re + (1 + a) * boxcarH) ≤
        c2 * (((1 + 2 * a) * ((dNegReLUb.hi : ℝ) / (DSCALE : ℝ)) +
          coeffB * ((dBStripUb.hi : ℝ) / (DSCALE : ℝ))) + (1 + a) *
            ((hTrueUb : ℝ) / (DSCALE : ℝ))) := by
      refine mul_le_mul_of_nonneg_left ?_ hc2_nn
      have h1 := mul_le_mul_of_nonneg_left (hnegReL_ub z hz) (by linarith : (0 : ℝ) ≤ 1 + 2 * a)
      have h2 := mul_le_mul_of_nonneg_left hH_ub (by linarith : (0 : ℝ) ≤ 1 + a)
      linarith
    have hexp2_mem : exp2D.Mem (c2 * (((1 + 2 * a) * ((dNegReLUb.hi : ℝ) / (DSCALE : ℝ)) +
        coeffB * ((dBStripUb.hi : ℝ) / (DSCALE : ℝ))) + (1 + a) *
          ((hTrueUb : ℝ) / (DSCALE : ℝ)))) := by
      rw [hexp2_def]
      exact dMul_mem hc2M (dAdd_mem
        (dAdd_mem (dMul_mem (dAdd_mem dOne_mem (by simpa using dScaleInt_mem 2 haM)) ⟨hNegReL_le,
          le_rfl⟩)
                  (dMul_mem hcbM ⟨hBStrip_le, le_rfl⟩))
        (dMul_mem (dAdd_mem dOne_mem haM) ⟨le_rfl, le_rfl⟩))
    refine (hexp_le.trans hexp2_mem.2).trans ?_
    rw [hmax_def]
    exact div_le_div_of_nonneg_right (Int.cast_le.mpr (le_max_right _ _)) dscale_pos.le
  -- 2. Apply `analytic_trapezoid_error_real` to `X1` and `X2`:
  have hQ1 := analytic_trapezoid_error_real (N := NQUAD) (σ := 28 / 100) (by decide) (by norm_num)
    hX1_ofReal hX1_per hX1_diff hX1_bd
  have hQ2 := analytic_trapezoid_error_real (N := NQUAD) (σ := 28 / 100) (by decide) (by norm_num)
    hX2_ofReal hX2_per hX2_diff hX2_bd
  -- 3. Bound `trapSumReal NQUAD X1 <= T_X_hat * fac1` and `trapSumReal NQUAD X2 <= T_Xp_hat *
  -- fac2`:
  have hM2_nn : ∀ x : ℝ, 0 ≤ boxcarM2 x := fun x => by
    unfold boxcarM2; linarith [Real.neg_one_le_cos x]
  have hM2_even : ∀ x : ℝ, boxcarM2 (-x) = boxcarM2 x := fun x => by
    unfold boxcarM2; rw [Real.cos_neg]
  have hM2_per : Function.Periodic boxcarM2 (2 * Real.pi) := fun x => by
    unfold boxcarM2; rw [Real.cos_add_two_pi]
  have hM2_48 : boxcarM2 (quadNode 48) = 0 := by
    unfold boxcarM2 quadNode
    have : 2 * Real.pi * ((48 : ℕ) : ℝ) / (NQUAD : ℝ) = Real.pi := by norm_num [NQUAD]; ring
    rw [this, Real.cos_pi]; ring
  obtain ⟨hEL0, hEB0, hEH0⟩ := boxcar_err_dyad_zero
  -- Node-wise perturbation bounds `|u(x_j) - uHat(j)| <= eU` and `|(a*v - u) - (a*vHat - uHat)| <=
  -- eAVU`:
  have heU_node : ∀ j : Fin 48, |boxcarU (quadNode j.1) - uHatR j.1| ≤
    (euD.hi : ℝ) / (DSCALE : ℝ) := by
    intro j
    have hj := hLB ⟨j.1, by omega⟩
    have htri : |boxcarU (quadNode j.1) - uHatR j.1| ≤
        |boxcarL (quadNode j.1) - lHatR j.1| + (boxcarKappa - 1) * |boxcarB (quadNode j.1) -
          bHatR j.1| +
        |boxcarH - hHatR| := by
      have hd : boxcarU (quadNode j.1) - uHatR j.1 =
          (boxcarL (quadNode j.1) - lHatR j.1) +
          (boxcarKappa - 1) * (boxcarB (quadNode j.1) - bHatR j.1) + (-(boxcarH - hHatR)) := by
        unfold boxcarU uHatR; ring
      rw [hd]
      have h1 := abs_add_le ((boxcarL (quadNode j.1) - lHatR j.1) +
          (boxcarKappa - 1) * (boxcarB (quadNode j.1) - bHatR j.1)) (-(boxcarH - hHatR))
      have h2 := abs_add_le (boxcarL (quadNode j.1) - lHatR j.1)
          ((boxcarKappa - 1) * (boxcarB (quadNode j.1) - bHatR j.1))
      rw [abs_neg] at h1
      rw [abs_mul, abs_of_pos (by unfold boxcarKappa; norm_num : (0 : ℝ) < boxcarKappa - 1)] at h2
      linarith
    have hmem : euD.Mem ((|boxcarL (quadNode j.1) - lHatR j.1| +
        (boxcarKappa - 1) * |boxcarB (quadNode j.1) - bHatR j.1|) + |boxcarH - hHatR|) := by
      rw [heu_def]
      exact dAdd_mem (dAdd_mem ⟨hEL0.1.trans (abs_nonneg _), hj.1⟩
        (dMul_mem (dSub_mem dKappa_mem dOne_mem) ⟨hEB0.1.trans (abs_nonneg _), hj.2⟩))
        ⟨hEH0.1.trans (abs_nonneg _), heH⟩
    exact htri.trans hmem.2
  have heAVU_node : ∀ j : Fin 48,
      |(a * boxcarV (quadNode j.1) - boxcarU (quadNode j.1)) - (a * vHatR j.1 - uHatR j.1)| ≤
      (eavuD.hi : ℝ) / (DSCALE : ℝ) := by
    intro j
    have hj := hLB ⟨j.1, by omega⟩
    have htri : |(a * boxcarV (quadNode j.1) - boxcarU (quadNode j.1)) - (a * vHatR j.1 -
      uHatR j.1)| ≤
        (1 + 2 * a) * |boxcarL (quadNode j.1) - lHatR j.1| +
        coeffB * |boxcarB (quadNode j.1) - bHatR j.1| +
        (1 + a) * |boxcarH - hHatR| := by
      have hd : (a * boxcarV (quadNode j.1) - boxcarU (quadNode j.1)) - (a * vHatR j.1 -
        uHatR j.1) =
          (-(1 + 2 * a) * (boxcarL (quadNode j.1) - lHatR j.1)) +
          (a * (2 - boxcarKappa) - (boxcarKappa - 1)) * (boxcarB (quadNode j.1) - bHatR j.1) +
          (1 + a) * (boxcarH - hHatR) := by
        unfold boxcarU boxcarV uHatR vHatR; ring
      rw [hd]
      have h1 := abs_add_le ((-(1 + 2 * a) * (boxcarL (quadNode j.1) - lHatR j.1)) +
          (a * (2 - boxcarKappa) - (boxcarKappa - 1)) * (boxcarB (quadNode j.1) - bHatR j.1))
        ((1 + a) * (boxcarH - hHatR))
      have h2 := abs_add_le (-(1 + 2 * a) * (boxcarL (quadNode j.1) - lHatR j.1))
        ((a * (2 - boxcarKappa) - (boxcarKappa - 1)) * (boxcarB (quadNode j.1) - bHatR j.1))
      rw [abs_mul, abs_neg, abs_of_pos (by linarith : (0 : ℝ) < 1 + 2 * a),
        abs_mul, ← hcoeffB_eq] at h2
      rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 1 + a)] at h1
      linarith
    have hmem : eavuD.Mem (((1 + 2 * a) * |boxcarL (quadNode j.1) - lHatR j.1| +
        coeffB * |boxcarB (quadNode j.1) - bHatR j.1|) + (1 + a) * |boxcarH - hHatR|) := by
      rw [heavu_def]
      exact dAdd_mem
        (dAdd_mem (dMul_mem (dAdd_mem dOne_mem (by simpa using dScaleInt_mem 2 haM)) ⟨hEL0.1.trans
          (abs_nonneg _), hj.1⟩)
                  (dMul_mem hcbM ⟨hEB0.1.trans (abs_nonneg _), hj.2⟩))
        (dMul_mem (dAdd_mem dOne_mem haM) ⟨hEH0.1.trans (abs_nonneg _), heH⟩)
    exact htri.trans hmem.2
  have hOuterX_mem : (dOuterSumX c1D deltaD).Mem
      ((∑ j : Fin 48, (symWgt j.1 : ℝ) * (boxcarM2 (quadNode j.1) *
        (2 : ℝ) ^ (c1 * (Delta - uHatR j.1)))) / (NQUAD : ℝ)) := by
    unfold dOuterSumX
    refine dDivNat_mem (n := NQUAD) (dFoldAdd_mem fun j => ?_) (by decide)
    have hm2 : (dAdd (dOfInt 2) (dScaleInt 2 (cosNodeFn j.1))).Mem (boxcarM2 (quadNode j.1)) := by
      unfold boxcarM2 quadNode
      exact dAdd_mem (by simpa using dOfInt_mem 2) (by
        simpa using dScaleInt_mem 2 (cosNodeFn_mem j.1))
    have hpow : (dPow2 6 (dMul c1D (dSub deltaD (uHatFn j.1)))).Mem
        ((2 : ℝ) ^ (c1 * (Delta - uHatR j.1))) :=
      dPow2_mem (dMul_mem hc1M (dSub_mem hdeltaM (uHatFn_vHatFn_mem ⟨j.1, by omega⟩).1))
        (hb_nodes j).1 (hb_nodes j).2.1
    exact dScaleInt_mem (symWgt j.1) (dMul_mem hm2 hpow)
  have hOuterXp_mem : (dOuterSumXp c2D aD).Mem
      ((∑ j : Fin 48, (symWgt j.1 : ℝ) * (boxcarM2 (quadNode j.1) *
        (2 : ℝ) ^ (c2 * (a * vHatR j.1 - uHatR j.1)))) / (NQUAD : ℝ)) := by
    unfold dOuterSumXp
    refine dDivNat_mem (n := NQUAD) (dFoldAdd_mem fun j => ?_) (by decide)
    have hm2 : (dAdd (dOfInt 2) (dScaleInt 2 (cosNodeFn j.1))).Mem (boxcarM2 (quadNode j.1)) := by
      unfold boxcarM2 quadNode
      exact dAdd_mem (by simpa using dOfInt_mem 2) (by
        simpa using dScaleInt_mem 2 (cosNodeFn_mem j.1))
    have hpow : (dPow2 6 (dMul c2D (dSub (dMul aD (vHatFn j.1)) (uHatFn j.1)))).Mem
        ((2 : ℝ) ^ (c2 * (a * vHatR j.1 - uHatR j.1))) :=
      dPow2_mem (dMul_mem hc2M (dSub_mem (dMul_mem haM (uHatFn_vHatFn_mem ⟨j.1, by omega⟩).2)
        (uHatFn_vHatFn_mem ⟨j.1, by omega⟩).1))
        (hb_nodes j).2.2.1 (hb_nodes j).2.2.2
    exact dScaleInt_mem (symWgt j.1) (dMul_mem hm2 hpow)
  have heu_nn : 0 ≤ (euD.hi : ℝ) / (DSCALE : ℝ) := (abs_nonneg _).trans (heU_node ⟨0, by decide⟩)
  have heavu_nn : 0 ≤ (eavuD.hi : ℝ) / (DSCALE : ℝ) := (abs_nonneg _).trans (heAVU_node ⟨0, by
    decide⟩)
  have hfac1_mem : fac1D.Mem ((2 : ℝ) ^ (c1 * ((euD.hi : ℝ) / (DSCALE : ℝ)))) := by
    rw [hfac1_def]
    refine dPow2_mem (dMul_mem hc1M ⟨?_, le_rfl⟩) hb_f1_lo hb_f1_hi
    have h0 : euD.Mem 0 := by
      rw [heu_def]
      simpa using dAdd_mem (dAdd_mem hEL0 (dMul_mem (dSub_mem dKappa_mem dOne_mem) hEB0)) hEH0
    exact h0.1.trans heu_nn
  have hfac2_mem : fac2D.Mem ((2 : ℝ) ^ (c2 * ((eavuD.hi : ℝ) / (DSCALE : ℝ)))) := by
    rw [hfac2_def]
    refine dPow2_mem (dMul_mem hc2M ⟨?_, le_rfl⟩) hb_f2_lo hb_f2_hi
    have h0 : eavuD.Mem 0 := by
      rw [heavu_def]
      simpa using dAdd_mem
        (dAdd_mem (dMul_mem (dAdd_mem dOne_mem (by simpa using dScaleInt_mem 2 haM)) hEL0)
                  (dMul_mem hcbM hEB0))
        (dMul_mem (dAdd_mem dOne_mem haM) hEH0)
    exact h0.1.trans heavu_nn
  have hout_nn : 0 ≤ (outErrD.hi : ℝ) / (DSCALE : ℝ) :=
    (abs_nonneg _).trans (hQ1.trans houtErr_mem.2)
  constructor
  · have htrap_le : trapSumReal NQUAD (fun x => boxcarM2 x * (2 : ℝ) ^ (c1 * (Delta - boxcarU x))) ≤
        ((∑ j : Fin 48, (symWgt j.1 : ℝ) * (boxcarM2 (quadNode j.1) *
          (2 : ℝ) ^ (c1 * (Delta - uHatR j.1)))) / (NQUAD : ℝ)) *
        (2 : ℝ) ^ (c1 * ((euD.hi : ℝ) / (DSCALE : ℝ))) := by
      rw [trapSumReal_96_even (fun x => by rw [hM2_even, boxcarU_even])
        (fun x => by rw [hM2_per, boxcarU_per]), Fin.sum_univ_castSucc]
      simp only [Fin.val_last, hM2_48, zero_mul, mul_zero, add_zero, Fin.val_castSucc]
      rw [div_mul_eq_mul_div, Finset.sum_mul]
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => ?_) (by positivity)
      have hw : (0 : ℝ) ≤ (symWgt j.1 : ℝ) := by unfold symWgt; split_ifs <;> norm_num
      rw [mul_assoc, mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (hM2_nn _)) hw
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have h1 := (abs_le.mp (heU_node j)).1
      have h2 : c1 * (Delta - boxcarU (quadNode j.1)) ≤
          c1 * (Delta - uHatR j.1 + (euD.hi : ℝ) / (DSCALE : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) hc1_nn
      linarith
    have hprod_mem := dMul_mem hOuterX_mem hfac1_mem
    have hadd_mem := dAdd_mem hprod_mem
      (⟨by simpa using hout_nn, le_rfl⟩ : (⟨0, outErrD.hi⟩ : Dyad).Mem ((outErrD.hi : ℝ) /
        (DSCALE : ℝ)))
    have havg_le : circleAvgReal (fun x => boxcarM2 x * (2 : ℝ) ^ (c1 * (Delta - boxcarU x))) ≤
        trapSumReal NQUAD (fun x => boxcarM2 x * (2 : ℝ) ^ (c1 * (Delta - boxcarU x))) +
        (outErrD.hi : ℝ) / (DSCALE : ℝ) := by
      linarith [(abs_le.mp (hQ1.trans houtErr_mem.2)).1]
    exact havg_le.trans ((add_le_add htrap_le le_rfl).trans hadd_mem.2)
  · have htrap_le : trapSumReal NQUAD (fun x => boxcarM2 x * (2 : ℝ) ^ (c2 * (a * boxcarV x -
    boxcarU x))) ≤
        ((∑ j : Fin 48, (symWgt j.1 : ℝ) * (boxcarM2 (quadNode j.1) *
          (2 : ℝ) ^ (c2 * (a * vHatR j.1 - uHatR j.1)))) / (NQUAD : ℝ)) *
        (2 : ℝ) ^ (c2 * ((eavuD.hi : ℝ) / (DSCALE : ℝ))) := by
      rw [trapSumReal_96_even (fun x => by rw [hM2_even, boxcarU_even, boxcarV_even])
        (fun x => by rw [hM2_per, boxcarU_per, boxcarV_per]), Fin.sum_univ_castSucc]
      simp only [Fin.val_last, hM2_48, zero_mul, mul_zero, add_zero, Fin.val_castSucc]
      rw [div_mul_eq_mul_div, Finset.sum_mul]
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => ?_) (by positivity)
      have hw : (0 : ℝ) ≤ (symWgt j.1 : ℝ) := by unfold symWgt; split_ifs <;> norm_num
      rw [mul_assoc, mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (hM2_nn _)) hw
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have h1 := (abs_le.mp (heAVU_node j)).2
      have h2 : c2 * (a * boxcarV (quadNode j.1) - boxcarU (quadNode j.1)) ≤
          c2 * (a * vHatR j.1 - uHatR j.1 + (eavuD.hi : ℝ) / (DSCALE : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) hc2_nn
      linarith
    have hprod_mem := dMul_mem hOuterXp_mem hfac2_mem
    have hadd_mem := dAdd_mem hprod_mem
      (⟨by simpa using hout_nn, le_rfl⟩ : (⟨0, outErrD.hi⟩ : Dyad).Mem ((outErrD.hi : ℝ) /
        (DSCALE : ℝ)))
    have havg_le : circleAvgReal (fun x => boxcarM2 x * (2 : ℝ) ^ (c2 * (a * boxcarV x -
      boxcarU x))) ≤
        trapSumReal NQUAD (fun x => boxcarM2 x * (2 : ℝ) ^ (c2 * (a * boxcarV x - boxcarU x))) +
        (outErrD.hi : ℝ) / (DSCALE : ℝ) := by
      linarith [(abs_le.mp (hQ2.trans houtErr_mem.2)).1]
    exact havg_le.trans ((add_le_add htrap_le le_rfl).trans hadd_mem.2)

/-- **Proposition 3.1 (M3 Cert B, `0.48885 n`):**
at `tau = 48883/100000`, `eta = 51759/100000` (`Delta = 2876/100000`, `Gamma = 46007/100000`,
`a = 2876/46007`), `c1 = 834/100`, `c2 = 814/100`, BOTH Boxcar-10 continuous filtering moments
are strictly `< 2^(51748 / 100000)`. -/
theorem boxcar10_prop_3_1_certB :
    circleAvgReal (fun x => boxcarM2 x *
      (2 : ℝ) ^ ((834 / 100 : ℝ) * ((2876 / 100000 : ℝ) - boxcarU x))) <
      (2 : ℝ) ^ (51748 / 100000 : ℝ) ∧
    circleAvgReal (fun x => boxcarM2 x *
      (2 : ℝ) ^ ((814 / 100 : ℝ) * ((2876 / 46007 : ℝ) * boxcarV x - boxcarU x))) <
      (2 : ℝ) ^ (51748 / 100000 : ℝ) := by
  have hok := certB_outer_quad_ok
  have hgen := boxcar_outer_moment_general
    (c1 := 834 / 100) (c2 := 814 / 100) (Delta := 2876 / 100000) (a := 2876 / 46007)
    (coeffB := 606989 / 23003500)
    (c1D := dC1B) (c2D := dC2B) (deltaD := dDeltaB) (aD := dAB) (coeffBD := dCoeffBB)
    (euD := dEUB) (eavuD := dEAVUB) (fac1D := dFac1B) (fac2D := dFac2B)
    (exp1D := dExp1StripB) (exp2D := dExp2StripB) (outErrD := dOuterErrB)
    (maxExpS := maxExpStripB)
    (by norm_num) (by norm_num) (by norm_num)
    (by unfold boxcarKappa; norm_num)
    (by simpa [dC1B] using dOfRat_mem (p := 834) (q := 100) (by norm_num))
    (by simpa [dC2B] using dOfRat_mem (p := 814) (q := 100) (by norm_num))
    (by unfold dDeltaB; convert dOfRat_mem (p := 719) (q := 25000) (by norm_num) using 1; norm_num)
    (by simpa [dAB] using dOfRat_mem (p := 2876) (q := 46007) (by norm_num))
    (by simpa [dCoeffBB] using dOfRat_mem (p := 606989) (q := 23003500) (by norm_num))
    rfl rfl rfl rfl rfl rfl rfl rfl
    hok.2.2.1 hok.2.2.2.1 hok.2.2.2.2.1 hok.2.2.2.2.2.1
    hok.2.2.2.2.2.2.1 hok.2.2.2.2.2.2.2.1 hok.2.2.2.2.2.2.2.2.2.2
  have htgt : dTargetB.Mem ((2 : ℝ) ^ (51748 / 100000 : ℝ)) :=
    dPow2_mem (by simpa using dOfRat_mem (p := 51748) (q := 100000) (by norm_num))
      hok.2.2.2.2.2.2.2.2.1 hok.2.2.2.2.2.2.2.2.2.1
  constructor
  · exact lt_of_le_of_lt hgen.1 ((div_lt_div_of_pos_right
    (Int.cast_lt.mpr hok.1) dscale_pos).trans_le htgt.1)
  · exact lt_of_le_of_lt hgen.2 ((div_lt_div_of_pos_right
    (Int.cast_lt.mpr hok.2.1) dscale_pos).trans_le htgt.1)

/-- **Proposition 3.1 (M3 Cert A, `0.48956 n`, `beta = 1/2`):**
BOTH Boxcar-10 continuous filtering moments are strictly `< 2^(51828 / 100000)`. -/
theorem boxcar10_prop_3_1_certA :
    circleAvgReal (fun x => boxcarM2 x *
      (2 : ℝ) ^ ((833 / 100 : ℝ) * ((2886 / 100000 : ℝ) - boxcarU x))) <
      (2 : ℝ) ^ (51828 / 100000 : ℝ) ∧
    circleAvgReal (fun x => boxcarM2 x *
      (2 : ℝ) ^ ((814 / 100 : ℝ) * ((481 / 7678 : ℝ) * boxcarV x - boxcarU x))) <
      (2 : ℝ) ^ (51828 / 100000 : ℝ) := by
  have hok := certA_outer_quad_ok
  have hgen := boxcar_outer_moment_general
    (c1 := 833 / 100) (c2 := 814 / 100) (Delta := 2886 / 100000) (a := 481 / 7678)
    (coeffB := 101797 / 3839000)
    (c1D := dC1A) (c2D := dC2A) (deltaD := dDeltaA) (aD := dAA) (coeffBD := dCoeffBA)
    (euD := dEUA) (eavuD := dEAVUA) (fac1D := dFac1A) (fac2D := dFac2A)
    (exp1D := dExp1StripA) (exp2D := dExp2StripA) (outErrD := dOuterErrA)
    (maxExpS := maxExpStripA)
    (by norm_num) (by norm_num) (by norm_num)
    (by unfold boxcarKappa; norm_num)
    (by simpa [dC1A] using dOfRat_mem (p := 833) (q := 100) (by norm_num))
    (by simpa [dC2A] using dOfRat_mem (p := 814) (q := 100) (by norm_num))
    (by unfold dDeltaA; convert dOfRat_mem (p := 1443) (q := 50000) (by norm_num) using 1; norm_num)
    (by simpa [dAA] using dOfRat_mem (p := 481) (q := 7678) (by norm_num))
    (by simpa [dCoeffBA] using dOfRat_mem (p := 101797) (q := 3839000) (by norm_num))
    rfl rfl rfl rfl rfl rfl rfl rfl
    hok.2.2.1 hok.2.2.2.1 hok.2.2.2.2.1 hok.2.2.2.2.2.1
    hok.2.2.2.2.2.2.1 hok.2.2.2.2.2.2.2.1 hok.2.2.2.2.2.2.2.2.2.2
  have htgt : dTargetA.Mem ((2 : ℝ) ^ (51828 / 100000 : ℝ)) :=
    dPow2_mem (by simpa using dOfRat_mem (p := 51828) (q := 100000) (by norm_num))
      hok.2.2.2.2.2.2.2.2.1 hok.2.2.2.2.2.2.2.2.2.1
  constructor
  · exact lt_of_le_of_lt hgen.1 ((div_lt_div_of_pos_right
    (Int.cast_lt.mpr hok.1) dscale_pos).trans_le htgt.1)
  · exact lt_of_le_of_lt hgen.2 ((div_lt_div_of_pos_right
    (Int.cast_lt.mpr hok.2.1) dscale_pos).trans_le htgt.1)


/-! ### Part 6: Certified Section 2/4/5/6 Exponent Bundles (`Cert B: 0.48885n`, `Cert A: 0.48956n`)
-/

lemma dBinEntRat_mem {p : ℤ} {q : ℕ} (hq : 0 < q)
    (hp_pos : 0 < (dOfRat p q).lo) (hqp_pos : 0 < (dOfRat ((q : ℤ) - p) q).lo) :
    (dBinEntRat p q).Mem (Real.binEntropy ((p : ℝ) / (q : ℝ)) / Real.log 2) := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hpM : (dOfRat p q).Mem ((p : ℝ) / (q : ℝ)) := dOfRat_mem (p := p) hq
  have hqM : (dOfRat ((q : ℤ) - p) q).Mem (1 - (p : ℝ) / (q : ℝ)) := by
    have h := dOfRat_mem (p := (q : ℤ) - p) hq
    convert h using 1; push_cast; field_simp [hqR.ne']
  have heq : Real.binEntropy ((p : ℝ) / (q : ℝ)) / Real.log 2 =
      -((p : ℝ) / (q : ℝ) * Real.logb 2 ((p : ℝ) / (q : ℝ)) +
        (1 - (p : ℝ) / (q : ℝ)) * Real.logb 2 (1 - (p : ℝ) / (q : ℝ))) := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
    dsimp only; rw [Real.logb, Real.logb]; ring
  rw [heq]
  exact dNeg_mem (dAdd_mem (dMul_mem hpM (dLog2_mem hpM hp_pos))
    (dMul_mem hqM (dLog2_mem hqM hqp_pos)))

/-- Complete certified exponent bundle for **M3 Cert B (`O_c(2^{0.48885 n})`)**:
`tau = 48883/100000`, `eta = 51759/100000`, `beta = 14/37`, `K = 15`, `mu = 8802/100000`,
`theta = 851/100000`, `gamma = 36985/100000`, `r_T = 43112/1000000`, `guard = 1/100000`,
`eps = 1/10^8`, `final = 48885/100000`. -/
theorem certB_exponents_certified :
    let tau : ℝ := 48883 / 100000
    let eta : ℝ := 51759 / 100000
    let mom_fin : ℝ := 51753 / 100000
    let eps : ℝ := 1 / 100000000
    let d_thresh : ℝ := 11175 / 1000000
    let d_cheb : ℝ := 11165 / 1000000
    let prelim_cap : ℝ := 488840 / 1000000
    let beta : ℝ := 14 / 37
    let mu : ℝ := 8802 / 100000
    let K : ℝ := 15
    let theta : ℝ := 851 / 100000
    let gamma : ℝ := 36985 / 100000
    let r_T : ℝ := 43112 / 1000000
    let guard : ℝ := 1 / 100000
    let inter : ℝ := 488845 / 1000000
    let final : ℝ := 48885 / 100000
    (-eta + mom_fin + 48 * eps < -(5 / 100000 : ℝ)) ∧
    (d_cheb < d_thresh ∧ (1 / 2 : ℝ) - d_cheb < prelim_cap ∧ prelim_cap < inter) ∧
    (K * beta * mu < 1 / 2) ∧
    (5 / 1000 < 1 - d_thresh / (K * theta * mu)) ∧
    (gamma < beta - theta) ∧
    (1 - Real.binEntropy beta / Real.log 2 < r_T) ∧
    ((1 / 2 : ℝ) + (Real.binEntropy (beta / 2) / Real.log 2 - 1 / 2 - gamma + r_T) * mu < tau) ∧
    (1 + (2 * (Real.binEntropy (beta / 2) / Real.log 2) - 1 - gamma + r_T) * mu - eta + guard <
      tau) ∧
    (Real.binEntropy (beta * mu) / Real.log 2 + beta * mu + guard < eta) ∧
    ((1 / 4 : ℝ) + (1 + r_T) * mu < tau) ∧
    (eta / 2 < inter ∧ tau + 20 * eps < inter ∧ inter < final) := by
  have he := certB_entropy_dyad_ok
  have h_b := dBinEntRat_mem (p := 14) (q := 37) (by norm_num) he.1 he.2.1
  have h_b2 := dBinEntRat_mem (p := 7) (q := 37) (by norm_num) he.2.2.1 he.2.2.2.1
  have h_bm := dBinEntRat_mem (p := 123228) (q := 3700000) (by norm_num) he.2.2.2.2.1 he.2.2.2.2.2.1
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_, ?_, ?_, by norm_num, by norm_num⟩
  · have h1 := dSub_mem dOne_mem h_b
    have h2 : (dOfRat 43112 1000000).Mem (43112 / 1000000 : ℝ) := by
      simpa using dOfRat_mem (p := 43112) (q := 1000000) (by norm_num)
    exact lt_of_le_of_lt h1.2 ((div_lt_div_of_pos_right
      (Int.cast_lt.mpr he.2.2.2.2.2.2.1) dscale_pos).trans_le h2.1)
  · have hhalf : (14 / 37 : ℝ) / 2 = (7 : ℝ) / (37 : ℝ) := by norm_num
    rw [hhalf]
    have hmem := dAdd_mem (dOfRat_mem (p := 1) (q := 2) (by norm_num))
      (dMul_mem (dAdd_mem (dSub_mem (dSub_mem h_b2 (dOfRat_mem (p := 1) (q := 2) (by norm_num)))
        (dOfRat_mem (p := 36985) (q := 100000) (by norm_num)))
        (dOfRat_mem (p := 43112) (q := 1000000) (by norm_num)))
        (dOfRat_mem (p := 8802) (q := 100000) (by norm_num)))
    have htau := dOfRat_mem (p := 48883) (q := 100000) (by norm_num)
    have hlt := lt_of_le_of_lt hmem.2 ((div_lt_div_of_pos_right
      (Int.cast_lt.mpr he.2.2.2.2.2.2.2.1) dscale_pos).trans_le htau.1)
    simpa using hlt
  · have hhalf : (14 / 37 : ℝ) / 2 = (7 : ℝ) / (37 : ℝ) := by norm_num
    rw [hhalf]
    have hmem := dAdd_mem (dSub_mem (dAdd_mem dOne_mem
      (dMul_mem (dAdd_mem (dSub_mem (dSub_mem (dScaleInt_mem 2 h_b2) dOne_mem)
        (dOfRat_mem (p := 36985) (q := 100000) (by norm_num)))
        (dOfRat_mem (p := 43112) (q := 1000000) (by norm_num)))
        (dOfRat_mem (p := 8802) (q := 100000) (by norm_num))))
      (dOfRat_mem (p := 51759) (q := 100000) (by norm_num)))
      (dOfRat_mem (p := 1) (q := 100000) (by norm_num))
    have htau := dOfRat_mem (p := 48883) (q := 100000) (by norm_num)
    have hlt := lt_of_le_of_lt hmem.2 ((div_lt_div_of_pos_right
      (Int.cast_lt.mpr he.2.2.2.2.2.2.2.2.1) dscale_pos).trans_le htau.1)
    simpa using hlt
  · have hprod : (14 / 37 : ℝ) * (8802 / 100000 : ℝ) = (123228 : ℝ) / (3700000 : ℝ) := by norm_num
    rw [hprod]
    have hmem := dAdd_mem (dAdd_mem h_bm (dOfRat_mem (p := 123228) (q := 3700000) (by norm_num)))
      (dOfRat_mem (p := 1) (q := 100000) (by norm_num))
    have heta := dOfRat_mem (p := 51759) (q := 100000) (by norm_num)
    have hlt := lt_of_le_of_lt hmem.2 ((div_lt_div_of_pos_right
      (Int.cast_lt.mpr he.2.2.2.2.2.2.2.2.2) dscale_pos).trans_le heta.1)
    simpa using hlt

/-- Complete certified exponent bundle for **M3 Cert A (`O_c(2^{0.48956 n})`, `beta = 1/2`)**. -/
theorem certA_exponents_certified :
    let tau : ℝ := 48954 / 100000
    let eta : ℝ := 51840 / 100000
    let mom_fin : ℝ := 51833 / 100000
    let eps : ℝ := 1 / 100000000
    let d_thresh : ℝ := 10465 / 1000000
    let d_cheb : ℝ := 10455 / 1000000
    let prelim_cap : ℝ := 489550 / 1000000
    let beta : ℝ := 1 / 2
    let mu : ℝ := 5908 / 100000
    let K : ℝ := 16
    let theta : ℝ := 1114 / 100000
    let gamma : ℝ := 48884 / 100000
    let guard : ℝ := 1 / 100000
    let inter : ℝ := 489555 / 1000000
    let final : ℝ := 48956 / 100000
    (-eta + mom_fin + 48 * eps < -(5 / 100000 : ℝ)) ∧
    (d_cheb < d_thresh ∧ (1 / 2 : ℝ) - d_cheb < prelim_cap ∧ prelim_cap < inter) ∧
    (K * beta * mu < 1 / 2) ∧
    (5 / 1000 < 1 - d_thresh / (K * theta * mu)) ∧
    (gamma < beta - theta) ∧
    ((1 / 2 : ℝ) + (Real.binEntropy (beta / 2) / Real.log 2 - 1 / 2 - gamma) * mu < tau) ∧
    (1 + (2 * (Real.binEntropy (beta / 2) / Real.log 2) - 1 - gamma) * mu - eta + guard < tau) ∧
    (Real.binEntropy mu / Real.log 2 + mu + guard < eta) ∧
    ((1 / 4 : ℝ) + mu < tau) ∧
    (eta / 2 < inter ∧ tau + 20 * eps < inter ∧ inter < final) := by
  have he := certA_entropy_dyad_ok
  have h_q := dBinEntRat_mem (p := 1) (q := 4) (by norm_num) he.1 he.2.1
  have h_m := dBinEntRat_mem (p := 5908) (q := 100000) (by norm_num) he.2.2.2.2.1 he.2.2.2.2.2.1
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, by
    norm_num, by norm_num⟩
  · have hhalf : (1 / 2 : ℝ) / 2 = (1 : ℝ) / (4 : ℝ) := by norm_num
    rw [hhalf]
    have hmem := dAdd_mem (dOfRat_mem (p := 1) (q := 2) (by norm_num))
      (dMul_mem (dSub_mem (dSub_mem h_q (dOfRat_mem (p := 1) (q := 2) (by norm_num)))
        (dOfRat_mem (p := 48884) (q := 100000) (by norm_num)))
        (dOfRat_mem (p := 5908) (q := 100000) (by norm_num)))
    have htau := dOfRat_mem (p := 48954) (q := 100000) (by norm_num)
    have hlt := lt_of_le_of_lt hmem.2 ((div_lt_div_of_pos_right
      (Int.cast_lt.mpr he.2.2.2.2.2.2.1) dscale_pos).trans_le htau.1)
    simpa using hlt
  · have hhalf : (1 / 2 : ℝ) / 2 = (1 : ℝ) / (4 : ℝ) := by norm_num
    rw [hhalf]
    have hmem := dAdd_mem (dSub_mem (dAdd_mem dOne_mem
      (dMul_mem (dSub_mem (dSub_mem (dScaleInt_mem 2 h_q) dOne_mem)
        (dOfRat_mem (p := 48884) (q := 100000) (by norm_num)))
        (dOfRat_mem (p := 5908) (q := 100000) (by norm_num))))
      (dOfRat_mem (p := 51840) (q := 100000) (by norm_num)))
      (dOfRat_mem (p := 1) (q := 100000) (by norm_num))
    have htau := dOfRat_mem (p := 48954) (q := 100000) (by norm_num)
    have hlt := lt_of_le_of_lt hmem.2 ((div_lt_div_of_pos_right
      (Int.cast_lt.mpr he.2.2.2.2.2.2.2.1) dscale_pos).trans_le htau.1)
    simpa using hlt
  · have hmem := dAdd_mem (dAdd_mem h_m (dOfRat_mem (p := 5908) (q := 100000) (by norm_num)))
      (dOfRat_mem (p := 1) (q := 100000) (by norm_num))
    have heta := dOfRat_mem (p := 51840) (q := 100000) (by norm_num)
    have hlt := lt_of_le_of_lt hmem.2 ((div_lt_div_of_pos_right
      (Int.cast_lt.mpr he.2.2.2.2.2.2.2.2) dscale_pos).trans_le heta.1)
    simpa using hlt

end Papers.subset_sum_product_0488

