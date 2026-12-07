module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytic Strip Trapezoid Quadrature, Parseval Monotonicity, and Split-Contour Bounds

This module formalizes the complex-analytic machinery of OpenAI `[138]` Appendix A.3-A.4
and Lemma 3.2:
1. `periodic_contour_shift`: horizontal contour shift on a `2*pi`-periodic holomorphic strip via
   `Complex.integral_boundary_rect_eq_zero_of_differentiableOn`.
2. `fourierCoeff_decay_of_strip`: exponential decay `|c_k| <= B_0 * exp(-|k| * sigma)`.
3. `analytic_trapezoid_error` & `analytic_trapezoid_error_real`: exact Trefethen-Weideman /
   Appendix A (eq. A.6) trapezoid quadrature bound `|T_N(h) - int_T h| <= 2*B_0 / (exp(N*sigma)-1)`.
4. `parseval_strip_norm_mono` & `parseval_strip_norm_sub_one`: Parseval strip-norm monotonicity in
   `|y|` for real-on-`R` periodic holomorphic functions (Appendix A.4, eq. A.10).
5. `split_contour_Q_bound` & `split_contour_QB_bound`: split-contour Cauchy-Schwarz enclosures for
   `Q(z) - 1` and `Q(z)*B(z)` on `|Im z| <= 2*beta` (Appendix A.4, eqs. A.11-A.12).
6. `riemann_sum_lipschitz_error`: uniform `2*pi*L / P` Riemann-sum bound for Lemma 3.2.
-/

public section

namespace Papers.subset_sum_product_0488

open scoped BigOperators Real
open MeasureTheory Complex

/-! ### Part 1: Normalized Circle Averages and Trapezoidal Rule -/

lemma two_pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity

/-- Normalized complex integral over `[0, 2*pi]`. -/
@[expose] noncomputable def circleAvg (h : ℝ → ℂ) : ℂ :=
  ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ x in (0 : ℝ)..(2 * Real.pi), h x

/-- Normalized real integral over `[0, 2*pi]`. -/
@[expose] noncomputable def circleAvgReal (h : ℝ → ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi), h x

/-- `N`-point complex trapezoidal sum on `[0, 2*pi]`. -/
@[expose] noncomputable def trapSum (N : ℕ) (h : ℝ → ℂ) : ℂ :=
  ((N : ℝ)⁻¹ : ℂ) * ∑ j : Fin N, h (2 * Real.pi * (j.val : ℝ) / (N : ℝ))

/-- `N`-point real trapezoidal sum on `[0, 2*pi]`. -/
@[expose] noncomputable def trapSumReal (N : ℕ) (h : ℝ → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j : Fin N, h (2 * Real.pi * (j.val : ℝ) / (N : ℝ))

lemma circleAvg_ofReal (h : ℝ → ℝ) :
    circleAvg (fun x => (h x : ℂ)) = (circleAvgReal h : ℂ) := by
  unfold circleAvg circleAvgReal
  rw [intervalIntegral.integral_ofReal]
  push_cast
  rfl

lemma trapSum_ofReal (N : ℕ) (h : ℝ → ℝ) :
    trapSum N (fun x => (h x : ℂ)) = (trapSumReal N h : ℂ) := by
  unfold trapSum trapSumReal
  push_cast
  rfl

lemma norm_circleAvg_le {h : ℝ → ℂ} {B : ℝ}
    (hbound : ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ‖h x‖ ≤ B) :
    ‖circleAvg h‖ ≤ B := by
  unfold circleAvg
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg two_pi_pos.le]
  have hint : ‖∫ x in (0 : ℝ)..(2 * Real.pi), h x‖ ≤ B * |2 * Real.pi - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => by
      rw [Set.uIoc_of_le two_pi_pos.le] at hx
      exact hbound x ⟨hx.1.le, hx.2⟩
  rw [sub_zero, abs_of_pos two_pi_pos] at hint
  calc
    (2 * Real.pi)⁻¹ * ‖∫ x in (0 : ℝ)..(2 * Real.pi), h x‖
        ≤ (2 * Real.pi)⁻¹ * (B * (2 * Real.pi)) :=
          mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr two_pi_pos.le)
    _ = B := by field_simp [two_pi_pos.ne']

/-! ### Part 2: Elementary Complex Cosine & Exponential Identities -/

lemma real_cosh_le_cosh_of_abs_le {a b : ℝ} (h : |a| ≤ b) :
    Real.cosh a ≤ Real.cosh b := by
  rw [← Real.cosh_abs a, Real.cosh_eq, Real.cosh_eq]
  have h1 : Real.exp |a| ≤ Real.exp b := Real.exp_le_exp.mpr h
  have h2 : 0 ≤ Real.exp (-(|a| + b)) := (Real.exp_pos _).le
  have h3 : Real.exp (-|a|) - Real.exp (-b) =
      (Real.exp b - Real.exp |a|) * Real.exp (-(|a| + b)) := by
    rw [sub_mul, ← Real.exp_add, ← Real.exp_add]
    congr 2 <;> ring
  have h4 : Real.exp (-(|a| + b)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ |a| := abs_nonneg a
    linarith
  have h5 : Real.exp (-|a|) - Real.exp (-b) ≤ Real.exp b - Real.exp |a| := by
    rw [h3]
    nlinarith
  linarith

lemma norm_cos_mul_le_cosh (j : ℕ) (z : ℂ) {σ : ℝ} (hz : |z.im| ≤ σ) :
    ‖Complex.cos ((j : ℂ) * z)‖ ≤ Real.cosh ((j : ℝ) * σ) := by
  rw [Complex.cos, norm_div, Complex.norm_ofNat]
  have hre1 : (((j : ℂ) * z * Complex.I).re) = -((j : ℝ) * z.im) := by
    simp [Complex.mul_re, Complex.mul_im]
  have hre2 : ((-((j : ℂ) * z * Complex.I)).re) = (j : ℝ) * z.im := by
    simp [Complex.mul_re, Complex.mul_im]
  have htri : ‖Complex.exp ((j : ℂ) * z * Complex.I) +
      Complex.exp (-((j : ℂ) * z) * Complex.I)‖ ≤
      Real.exp (-((j : ℝ) * z.im)) + Real.exp ((j : ℝ) * z.im) := by
    rw [neg_mul]
    calc
      _ ≤ ‖Complex.exp ((j : ℂ) * z * Complex.I)‖ +
            ‖Complex.exp (-((j : ℂ) * z * Complex.I))‖ := norm_add_le _ _
      _ = Real.exp (-((j : ℝ) * z.im)) + Real.exp ((j : ℝ) * z.im) := by
            rw [Complex.norm_exp, Complex.norm_exp, hre1, hre2]
  have hcosh_eq : (Real.exp (-((j : ℝ) * z.im)) + Real.exp ((j : ℝ) * z.im)) / 2 =
      Real.cosh ((j : ℝ) * z.im) := by
    rw [Real.cosh_eq, add_comm]
  have hcosh_le : Real.cosh ((j : ℝ) * z.im) ≤ Real.cosh ((j : ℝ) * σ) := by
    apply real_cosh_le_cosh_of_abs_le
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg j)]
    exact mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg j)
  calc
    ‖Complex.exp ((j : ℂ) * z * Complex.I) + Complex.exp (-((j : ℂ) * z) * Complex.I)‖ / 2
        ≤ (Real.exp (-((j : ℝ) * z.im)) + Real.exp ((j : ℝ) * z.im)) / 2 :=
          div_le_div_of_nonneg_right htri (by norm_num)
    _ = Real.cosh ((j : ℝ) * z.im) := hcosh_eq
    _ ≤ Real.cosh ((j : ℝ) * σ) := hcosh_le

lemma re_cos_mul_add_mul_I (j : ℕ) (w β : ℝ) :
    (Complex.cos ((j : ℂ) * ((w : ℂ) + (β : ℂ) * Complex.I))).re =
      Real.cos ((j : ℝ) * w) * Real.cosh ((j : ℝ) * β) := by
  have hmul : (j : ℂ) * ((w : ℂ) + (β : ℂ) * Complex.I) =
      (((j : ℝ) * w : ℝ) : ℂ) + (((j : ℝ) * β : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hmul, Complex.cos_add, Complex.cos_mul_I, Complex.sin_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

lemma norm_cexp_sq_eq_exp_two_re (z : ℂ) :
    ‖Complex.exp z‖ ^ 2 = Real.exp (2 * z.re) := by
  rw [Complex.norm_exp, sq, ← Real.exp_add, two_mul]

/-! ### Part 3: Periodic Contour Shift & Exponential Fourier Coefficient Decay -/

/-- Closed horizontal strip `|Im z| <= sigma`. -/
@[expose] def closedStrip (σ : ℝ) : Set ℂ := {z : ℂ | |z.im| ≤ σ}

/-- Horizontal contour shift on a `2*pi`-periodic holomorphic strip:
if `h` is `2*pi`-periodic and holomorphic on `closedStrip sigma`, then for all `|y| <= sigma`,
`int_0^{2*pi} h(x) dx = int_0^{2*pi} h(x + i*y) dx`. -/
theorem periodic_contour_shift {h : ℂ → ℂ} {σ y : ℝ}
    (hper : ∀ z : ℂ, h (z + (2 * Real.pi : ℝ)) = h z)
    (hdiff : DifferentiableOn ℂ h (closedStrip σ))
    (hy : |y| ≤ σ) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), h (x : ℂ) =
      ∫ x in (0 : ℝ)..(2 * Real.pi), h ((x : ℂ) + (y : ℂ) * Complex.I) := by
  let z₀ : ℂ := 0
  let w₀ : ℂ := ((2 * Real.pi : ℝ) : ℂ) + (y : ℂ) * Complex.I
  have hrect_sub : Set.uIcc z₀.re w₀.re ×ℂ Set.uIcc z₀.im w₀.im ⊆ closedStrip σ := by
    intro ζ hζ
    have him : ζ.im ∈ Set.uIcc (0 : ℝ) y := by
      simpa [z₀, w₀] using hζ.2
    change |ζ.im| ≤ σ
    rw [Set.mem_uIcc] at him
    rcases him with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_nonneg h1]
      exact h2.trans ((le_abs_self y).trans hy)
    · rw [abs_of_nonpos h2]
      have : -y ≤ |y| := neg_le_abs y
      linarith
  have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn h z₀ w₀
    (hdiff.mono hrect_sub)
  have hre_z : z₀.re = 0 := by simp [z₀]
  have him_z : z₀.im = 0 := by simp [z₀]
  have hre_w : w₀.re = 2 * Real.pi := by simp [w₀]
  have him_w : w₀.im = y := by simp [w₀]
  rw [hre_z, him_z, hre_w, him_w] at hcauchy
  have hvert : (∫ t in (0 : ℝ)..y, h (((2 * Real.pi : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
      ∫ t in (0 : ℝ)..y, h ((0 : ℝ) + (t : ℂ) * Complex.I) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    have heq : (((2 * Real.pi : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
        ((0 : ℝ) + (t : ℂ) * Complex.I) + (2 * Real.pi : ℝ) := by push_cast; ring
    rw [heq, hper]
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at hcauchy
  rw [hvert] at hcauchy
  have hcancel :
      (∫ x in (0 : ℝ)..(2 * Real.pi), h (x : ℂ)) -
      (∫ x in (0 : ℝ)..(2 * Real.pi), h ((x : ℂ) + (y : ℂ) * Complex.I)) = 0 := by
    simpa [sub_self] using hcauchy
  exact sub_eq_zero.mp hcancel

lemma fourier_coe_two_pi (k : ℤ) (x : ℝ) :
    @fourier (2 * Real.pi) k (x : AddCircle (2 * Real.pi)) =
      Complex.exp ((k : ℂ) * Complex.I * (x : ℂ)) := by
  rw [fourier_coe_apply]
  congr 1
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast two_pi_pos.ne'
  push_cast
  field_simp [hpi]

lemma fourierCoeffOn_two_pi_eq (g : ℝ → ℂ) (k : ℤ) :
    fourierCoeffOn two_pi_pos g k =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        ∫ x in (0 : ℝ)..(2 * Real.pi), g x * Complex.exp (-(k : ℂ) * Complex.I * (x : ℂ)) := by
  rw [fourierCoeffOn_eq_integral g k two_pi_pos]
  simp only [sub_zero, one_div]
  rw [Complex.real_smul, Complex.ofReal_inv]
  congr 1
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [fourier_coe_apply, smul_eq_mul, mul_comm]
  congr 2
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast two_pi_pos.ne'
  push_cast
  field_simp [hpi]
  ring

lemma fourierCoeffOn_zero_eq_circleAvg (g : ℝ → ℂ) :
    fourierCoeffOn two_pi_pos g 0 = circleAvg g := by
  rw [fourierCoeffOn_two_pi_eq]
  simp [circleAvg]

/-- Exponential decay of Fourier coefficients on a holomorphic strip `|Im z| <= sigma`:
`|fourierCoeffOn h k| <= B_0 * exp(-|k| * sigma)`. -/
theorem fourierCoeff_decay_of_strip {h : ℂ → ℂ} {σ B₀ : ℝ} (hσ : 0 ≤ σ)
    (hper : ∀ z : ℂ, h (z + (2 * Real.pi : ℝ)) = h z)
    (hdiff : DifferentiableOn ℂ h (closedStrip σ))
    (hbound : ∀ z ∈ closedStrip σ, ‖h z‖ ≤ B₀) (k : ℤ) :
    ‖fourierCoeffOn two_pi_pos (fun x : ℝ => h (x : ℂ)) k‖ ≤
      B₀ * Real.exp (-|(k : ℝ)| * σ) := by
  rw [fourierCoeffOn_two_pi_eq]
  let g : ℂ → ℂ := fun z => h z * Complex.exp (-(k : ℂ) * Complex.I * z)
  have hg_per : ∀ z : ℂ, g (z + (2 * Real.pi : ℝ)) = g z := by
    intro z
    dsimp only [g]
    rw [hper z]
    congr 1
    have hexp : -(k : ℂ) * Complex.I * (z + (2 * Real.pi : ℝ)) =
        -(k : ℂ) * Complex.I * z + (-k : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hg_diff : DifferentiableOn ℂ g (closedStrip σ) := by
    refine hdiff.mul ?_
    exact (Complex.differentiable_exp.comp
      ((differentiable_const _).mul differentiable_id)).differentiableOn
  let y : ℝ := if 0 ≤ k then -σ else σ
  have hy_abs : |y| ≤ σ := by
    dsimp only [y]
    split_ifs <;> simp [abs_of_nonneg hσ]
  have hky : (k : ℝ) * y = -|(k : ℝ)| * σ := by
    dsimp only [y]
    split_ifs with hk
    · have hkR : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      rw [abs_of_nonneg hkR]; ring
    · have hkR : (k : ℝ) < 0 := by exact_mod_cast (not_le.mp hk)
      rw [abs_of_neg hkR]; ring
  have hshift : ∫ x in (0 : ℝ)..(2 * Real.pi), g (x : ℂ) =
      ∫ x in (0 : ℝ)..(2 * Real.pi), g ((x : ℂ) + (y : ℂ) * Complex.I) :=
    periodic_contour_shift hg_per hg_diff hy_abs
  change ‖((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ x in (0 : ℝ)..(2 * Real.pi), g (x : ℂ)‖ ≤ _
  rw [hshift]
  have hg_bound : ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ‖g ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ B₀ * Real.exp (-|(k : ℝ)| * σ) := by
    intro x _
    dsimp only [g]
    rw [norm_mul, Complex.norm_exp]
    have hmem : ((x : ℂ) + (y : ℂ) * Complex.I) ∈ closedStrip σ := by
      change |((x : ℂ) + (y : ℂ) * Complex.I).im| ≤ σ
      simpa using hy_abs
    have hre : (-(k : ℂ) * Complex.I * ((x : ℂ) + (y : ℂ) * Complex.I)).re = (k : ℝ) * y := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre, hky]
    exact mul_le_mul_of_nonneg_right (hbound _ hmem) (Real.exp_pos _).le
  exact norm_circleAvg_le hg_bound

/-! ### Part 4: Analytic Trapezoid Rule Error Bound (Appendix A.3, eq. A.6) -/

/-- Discrete orthogonality of roots of unity over `Fin N`:
`(1/N) * sum_{j < N} exp(2*pi*i * k * j / N)` equals `1` if `N | k`, else `0`. -/
lemma avg_root_of_unity (N : ℕ) (hN : 0 < N) (k : ℤ) :
    ((N : ℝ)⁻¹ : ℂ) * ∑ j : Fin N,
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (j.val : ℂ) / (N : ℂ)) =
      if (N : ℤ) ∣ k then 1 else 0 := by
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ))
  have hpow : ∀ j : Fin N,
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (j.val : ℂ) / (N : ℂ)) = ω ^ j.val := by
    intro j
    dsimp only [ω]
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hpow]
  have hsum_range : ∑ j : Fin N, ω ^ j.val = ∑ j ∈ Finset.range N, ω ^ j :=
    Fin.sum_univ_eq_sum_range (fun j => ω ^ j) N
  rw [hsum_range]
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  by_cases hdvd : (N : ℤ) ∣ k
  · simp only [hdvd, ↓reduceIte]
    obtain ⟨m, rfl⟩ := hdvd
    have hω1 : ω = 1 := by
      dsimp only [ω]
      have hexp : 2 * Real.pi * Complex.I * ((N * m : ℤ) : ℂ) / (N : ℂ) =
          (m : ℤ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hN_ne]
      rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
    simp only [hω1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    push_cast
    field_simp [hN_ne]
  · simp only [hdvd, ↓reduceIte]
    have hω_ne1 : ω ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨m, hm⟩ := h1
      have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdiv : (k : ℂ) / (N : ℂ) = (m : ℂ) := by
        apply mul_left_cancel₀ h2pi_ne
        calc
          2 * Real.pi * Complex.I * ((k : ℂ) / (N : ℂ))
              = 2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ) := by ring
          _ = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
          _ = 2 * Real.pi * Complex.I * (m : ℂ) := by ring
      have hkm : (k : ℂ) = (N : ℂ) * (m : ℂ) := by
        rw [div_eq_iff hN_ne] at hdiv
        linear_combination hdiv
      have hkm_int : k = (N : ℤ) * m := by exact_mod_cast hkm
      exact hdvd ⟨m, hkm_int⟩
    have hgeom := geom_sum_mul ω N
    have hωN : ω ^ N = 1 := by
      dsimp only [ω]
      rw [← Complex.exp_nat_mul]
      have hexp : (N : ℂ) * (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ)) =
          (k : ℤ) * (2 * Real.pi * Complex.I) := by
        field_simp [hN_ne]
      rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
    rw [hωN, sub_self] at hgeom
    have hsum0 : ∑ j ∈ Finset.range N, ω ^ j = 0 :=
      (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hω_ne1)
    rw [hsum0, mul_zero]

lemma summable_exp_neg_abs_int {σ : ℝ} (hσ : 0 < σ) :
    Summable fun k : ℤ => Real.exp (-|(k : ℝ)| * σ) := by
  have hr : Real.exp (-σ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : Summable fun m : ℕ => (Real.exp (-σ)) ^ m :=
    summable_geometric_of_lt_one (Real.exp_pos (-σ)).le hr
  have h1 : ∀ s : Finset ℤ,
      ∑ k ∈ s, Real.exp (-|(k : ℝ)| * σ) ≤ 2 * (1 - Real.exp (-σ))⁻¹ := by
    intro s
    have hsplit : ∑ k ∈ s, Real.exp (-|(k : ℝ)| * σ) =
        (∑ k ∈ s.filter (0 ≤ ·), Real.exp (-|(k : ℝ)| * σ)) +
        (∑ k ∈ s.filter (fun k => ¬ 0 ≤ k), Real.exp (-|(k : ℝ)| * σ)) :=
      (Finset.sum_filter_add_sum_filter_not s (0 ≤ ·) _).symm
    rw [hsplit]
    have hA : ∑ k ∈ s.filter (0 ≤ ·), Real.exp (-|(k : ℝ)| * σ) ≤ (1 - Real.exp (-σ))⁻¹ := by
      let t := (s.filter (0 ≤ ·)).image Int.toNat
      have heq : ∑ k ∈ s.filter (0 ≤ ·), Real.exp (-|(k : ℝ)| * σ) =
          ∑ m ∈ t, (Real.exp (-σ)) ^ m := by
        refine Finset.sum_bij (fun k _ => k.toNat) (fun k hk => Finset.mem_image_of_mem _ hk)
          ?_ ?_ ?_
        · intro a ha b hb hab
          have ha0 : 0 ≤ a := (Finset.mem_filter.mp ha).2
          have hb0 : 0 ≤ b := (Finset.mem_filter.mp hb).2
          omega
        · intro m hm
          rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
          exact ⟨k, hk, rfl⟩
        · intro k hk
          have hk0 : 0 ≤ k := (Finset.mem_filter.mp hk).2
          have hcast : |(k : ℝ)| = (k.toNat : ℝ) := by
            have hkR : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
            rw [abs_of_nonneg hkR]
            exact_mod_cast (Int.toNat_of_nonneg hk0).symm
          rw [hcast, ← Real.exp_nat_mul]
          congr 1; ring
      rw [heq]
      exact (hgeom.sum_le_tsum t fun _ _ => pow_nonneg (Real.exp_pos _).le _).trans
        (le_of_eq (tsum_geometric_of_lt_one (Real.exp_pos (-σ)).le hr))
    have hB : ∑ k ∈ s.filter (fun k => ¬ 0 ≤ k), Real.exp (-|(k : ℝ)| * σ) ≤
        (1 - Real.exp (-σ))⁻¹ := by
      let t := (s.filter (fun k => ¬ 0 ≤ k)).image (fun k => (-k).toNat)
      have heq : ∑ k ∈ s.filter (fun k => ¬ 0 ≤ k), Real.exp (-|(k : ℝ)| * σ) =
          ∑ m ∈ t, (Real.exp (-σ)) ^ m := by
        refine Finset.sum_bij (fun k _ => (-k).toNat) (fun k hk => Finset.mem_image_of_mem _ hk)
          ?_ ?_ ?_
        · intro a ha b hb hab
          have ha0 : ¬ 0 ≤ a := (Finset.mem_filter.mp ha).2
          have hb0 : ¬ 0 ≤ b := (Finset.mem_filter.mp hb).2
          omega
        · intro m hm
          rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
          exact ⟨k, hk, rfl⟩
        · intro k hk
          have hk0 : k < 0 := not_le.mp (Finset.mem_filter.mp hk).2
          have hcast : |(k : ℝ)| = ((-k).toNat : ℝ) := by
            have hkR : (k : ℝ) < 0 := by exact_mod_cast hk0
            rw [abs_of_neg hkR]
            have : ((-k).toNat : ℤ) = -k := Int.toNat_of_nonneg (by omega)
            exact_mod_cast this.symm
          rw [hcast, ← Real.exp_nat_mul]
          congr 1; ring
      rw [heq]
      exact (hgeom.sum_le_tsum t fun _ _ => pow_nonneg (Real.exp_pos _).le _).trans
        (le_of_eq (tsum_geometric_of_lt_one (Real.exp_pos (-σ)).le hr))
    linarith
  exact summable_of_sum_le (fun _ => (Real.exp_pos _).le) h1

/-- **Analytic Trapezoid Rule Error Bound (Trefethen-Weideman / OpenAI `[138]` eq. A.6):**
For any `2*pi`-periodic function `h` holomorphic on `|Im z| <= sigma` (`sigma > 0`) with
`||h(z)|| <= B_0` there, and any `N >= 1`:
  `||T_N(h) - int_T h|| <= 2 * B_0 / (exp(N * sigma) - 1)`. -/
theorem analytic_trapezoid_error {h : ℂ → ℂ} {σ B₀ : ℝ} {N : ℕ}
    (hN : 0 < N) (hσ : 0 < σ)
    (hper : ∀ z : ℂ, h (z + (2 * Real.pi : ℝ)) = h z)
    (hdiff : DifferentiableOn ℂ h (closedStrip σ))
    (hbound : ∀ z ∈ closedStrip σ, ‖h z‖ ≤ B₀) :
    ‖trapSum N (fun x => h (x : ℂ)) - circleAvg (fun x => h (x : ℂ))‖ ≤
      2 * B₀ / (Real.exp ((N : ℝ) * σ) - 1) := by
  have : Fact (0 < 2 * Real.pi) := ⟨two_pi_pos⟩
  have hcont_real : Continuous (fun x : ℝ => h (x : ℂ)) := by
    refine hdiff.continuousOn.comp_continuous Complex.continuous_ofReal fun x => ?_
    change |((x : ℂ)).im| ≤ σ
    simpa using hσ.le
  have hper_real : Function.Periodic (fun x : ℝ => h (x : ℂ)) (2 * Real.pi) := fun x => by
    dsimp only
    have : ((x + 2 * Real.pi : ℝ) : ℂ) = (x : ℂ) + (2 * Real.pi : ℝ) := by push_cast; ring
    rw [this, hper]
  let F : C(AddCircle (2 * Real.pi), ℂ) :=
    ⟨hper_real.lift, continuous_coinduced_dom.mpr hcont_real⟩
  have hFc : ∀ k : ℤ, fourierCoeff F k = fourierCoeffOn two_pi_pos (fun x : ℝ => h (x : ℂ)) k := by
    intro k
    have h1 := fourierCoeff_eq_intervalIntegral (f := (F : AddCircle (2 * Real.pi) → ℂ)) k 0
    rw [h1, fourierCoeffOn_two_pi_eq]
    simp only [zero_add, one_div]
    rw [Complex.real_smul, Complex.ofReal_inv]
    congr 1
    refine intervalIntegral.integral_congr fun x _ => ?_
    change @fourier (2 * Real.pi) (-k) (x : AddCircle (2 * Real.pi)) • hper_real.lift x = _
    rw [Function.Periodic.lift_coe, fourier_coe_two_pi (-k) x, smul_eq_mul, mul_comm]
    simp
  let c : ℤ → ℂ := fun k => fourierCoeffOn two_pi_pos (fun x : ℝ => h (x : ℂ)) k
  have hc_decay : ∀ k : ℤ, ‖c k‖ ≤ B₀ * Real.exp (-|(k : ℝ)| * σ) := fun k =>
    fourierCoeff_decay_of_strip hσ.le hper hdiff hbound k
  have hnorm_summable : Summable fun k : ℤ => ‖c k‖ := by
    refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) hc_decay ?_
    exact (summable_exp_neg_abs_int hσ).mul_left B₀
  have hFc_summable : Summable (fourierCoeff F) := by
    rw [show fourierCoeff F = c from funext hFc]
    exact hnorm_summable.of_norm
  have hpt : ∀ x : ℝ, HasSum (fun k : ℤ => c k * Complex.exp ((k : ℂ) * Complex.I * (x : ℂ)))
      (h (x : ℂ)) := by
    intro x
    have hsum := has_pointwise_sum_fourier_series_of_summable hFc_summable
      (x : AddCircle (2 * Real.pi))
    have hval : F (x : AddCircle (2 * Real.pi)) = h (x : ℂ) :=
      Function.Periodic.lift_coe hper_real x
    rw [hval] at hsum
    refine hsum.congr_fun fun k => ?_
    rw [hFc k, smul_eq_mul, fourier_coe_two_pi k x]
  -- Average the Fourier series over the `N` trapezoid nodes:
  have htrap_hasSum : HasSum
      (fun k : ℤ => if (N : ℤ) ∣ k then c k else 0)
      (trapSum N (fun x => h (x : ℂ))) := by
    have hfin : HasSum
        (fun k : ℤ => ((N : ℝ)⁻¹ : ℂ) *
          ∑ j : Fin N, c k * Complex.exp ((k : ℂ) * Complex.I *
            ((2 * Real.pi * (j.val : ℝ) / (N : ℝ) : ℝ) : ℂ)))
        (trapSum N (fun x => h (x : ℂ))) := by
      have h1 : HasSum
          (fun k : ℤ => ∑ j : Fin N, c k * Complex.exp ((k : ℂ) * Complex.I *
            ((2 * Real.pi * (j.val : ℝ) / (N : ℝ) : ℝ) : ℂ)))
          (∑ j : Fin N, h ((2 * Real.pi * (j.val : ℝ) / (N : ℝ) : ℝ) : ℂ)) :=
        hasSum_sum fun j _ => hpt (2 * Real.pi * (j.val : ℝ) / (N : ℝ))
      exact h1.mul_left ((N : ℝ)⁻¹ : ℂ)
    refine hfin.congr_fun fun k => ?_
    rw [← Finset.mul_sum, ← mul_assoc, mul_comm ((N : ℝ)⁻¹ : ℂ) (c k), mul_assoc]
    have harg : ∀ j : Fin N,
        (k : ℂ) * Complex.I * ((2 * Real.pi * (j.val : ℝ) / (N : ℝ) : ℝ) : ℂ) =
        2 * Real.pi * Complex.I * (k : ℂ) * (j.val : ℂ) / (N : ℂ) := by
      intro j; push_cast; ring
    simp_rw [harg]
    rw [avg_root_of_unity N hN k]
    split_ifs <;> ring
  -- Subtract the `k = 0` term (`c 0 = circleAvg h`):
  have hc0 : c 0 = circleAvg (fun x => h (x : ℂ)) := fourierCoeffOn_zero_eq_circleAvg _
  have hdiff_hasSum : HasSum
      (fun k : ℤ => if k ≠ 0 ∧ (N : ℤ) ∣ k then c k else 0)
      (trapSum N (fun x => h (x : ℂ)) - circleAvg (fun x => h (x : ℂ))) := by
    have hzero : HasSum (fun k : ℤ => if k = 0 then c 0 else 0) (c 0) :=
      hasSum_ite_eq (0 : ℤ) (c 0)
    rw [← hc0]
    refine (htrap_hasSum.sub hzero).congr_fun fun k => ?_
    by_cases hk0 : k = 0
    · subst hk0; simp
    · simp [hk0]
  -- Bound the norm by summing the nonzero multiples `+- (m + 1) * N`:
  have hdiff_norm :
      ‖trapSum N (fun x => h (x : ℂ)) - circleAvg (fun x => h (x : ℂ))‖ ≤
        ∑' k : ℤ, ‖if k ≠ 0 ∧ (N : ℤ) ∣ k then c k else 0‖ := by
    have hsumm : Summable fun k : ℤ => ‖if k ≠ 0 ∧ (N : ℤ) ∣ k then c k else 0‖ := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hnorm_summable
      split_ifs <;> simp
    rw [← hdiff_hasSum.tsum_eq]
    exact norm_tsum_le_tsum_norm hsumm
  -- Evaluate the geometric series over positive and negative nonzero multiples of `N`:
  let r : ℝ := Real.exp (-((N : ℝ) * σ))
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt1 : r < 1 :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos (Nat.cast_pos.mpr hN) hσ))
  have hgeom_sum : ∑' m : ℕ, r ^ (m + 1) = 1 / (Real.exp ((N : ℝ) * σ) - 1) := by
    have h1 : (fun m : ℕ => r ^ (m + 1)) = fun m : ℕ => r * r ^ m := by
      funext m; rw [pow_succ']
    rw [h1, tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt1]
    have hexp_pos : 0 < Real.exp ((N : ℝ) * σ) := Real.exp_pos _
    have hexp_gt1 : 1 < Real.exp ((N : ℝ) * σ) :=
      Real.one_lt_exp_iff.mpr (mul_pos (Nat.cast_pos.mpr hN) hσ)
    have hr_inv : r = (Real.exp ((N : ℝ) * σ))⁻¹ := Real.exp_neg _
    rw [hr_inv]
    have h1r : 1 - (Real.exp ((N : ℝ) * σ))⁻¹ ≠ 0 := by
      have : (Real.exp ((N : ℝ) * σ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hexp_gt1
      linarith
    field_simp [hexp_pos.ne', (sub_pos.mpr hexp_gt1).ne', h1r]
  -- Split the `ℤ` sum into positive and negative nonzero multiples of `N`:
  have hsplit_Z :
      ∑' k : ℤ, ‖if k ≠ 0 ∧ (N : ℤ) ∣ k then c k else 0‖ ≤
        (∑' m : ℕ, B₀ * r ^ (m + 1)) + (∑' m : ℕ, B₀ * r ^ (m + 1)) := by
    have hpos_summ : Summable fun m : ℕ => B₀ * r ^ (m + 1) := by
      have h1 : Summable fun m : ℕ => r * r ^ m :=
        (summable_geometric_of_lt_one hr_pos.le hr_lt1).mul_left r
      exact (h1.congr fun m => (pow_succ' r m).symm).mul_left B₀
    have hsumm_lhs : Summable fun k : ℤ => ‖if k ≠ 0 ∧ (N : ℤ) ∣ k then c k else 0‖ := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hnorm_summable
      split_ifs <;> simp
    have hrew : (∑' k : ℤ, ‖if k ≠ 0 ∧ (N : ℤ) ∣ k then c k else 0‖) =
        (∑' m : ℕ, ‖c (((m + 1 : ℕ) : ℤ) * (N : ℤ))‖) +
        (∑' m : ℕ, ‖c (-(((m + 1 : ℕ) : ℤ) * (N : ℤ)))‖) := by
      -- Map `k : ℤ` to `Sum ℕ ℕ` on the support `{k ≠ 0 ∧ N ∣ k}` via `e : ℕ ⊕ ℕ ↪ ℤ`.
      let f : ℤ → ℝ := fun k => ‖if k ≠ 0 ∧ (N : ℤ) ∣ k then c k else 0‖
      let e : ℕ ⊕ ℕ ↪ ℤ :=
        ⟨fun s => match s with
          | Sum.inl m => ((m + 1 : ℕ) : ℤ) * (N : ℤ)
          | Sum.inr m => -(((m + 1 : ℕ) : ℤ) * (N : ℤ)), by
          intro a b hab
          have hN_pos : (0 : ℤ) < (N : ℤ) := Nat.cast_pos.mpr hN
          cases a with
          | inl m₁ =>
            cases b with
            | inl m₂ =>
              dsimp at hab
              have : ((m₁ + 1 : ℕ) : ℤ) = ((m₂ + 1 : ℕ) : ℤ) :=
                mul_right_cancel₀ hN_pos.ne' hab
              congr 1; omega
            | inr m₂ =>
              dsimp at hab
              have h1 : (0 : ℤ) < ((m₁ + 1 : ℕ) : ℤ) * (N : ℤ) := by positivity
              have h2 : (0 : ℤ) < ((m₂ + 1 : ℕ) : ℤ) * (N : ℤ) := by positivity
              push_cast at hab h1 h2
              linarith
          | inr m₁ =>
            cases b with
            | inl m₂ =>
              dsimp at hab
              have h1 : (0 : ℤ) < ((m₁ + 1 : ℕ) : ℤ) * (N : ℤ) := by positivity
              have h2 : (0 : ℤ) < ((m₂ + 1 : ℕ) : ℤ) * (N : ℤ) := by positivity
              push_cast at hab h1 h2
              linarith
            | inr m₂ =>
              dsimp at hab
              have heq : ((m₁ + 1 : ℕ) : ℤ) * (N : ℤ) = ((m₂ + 1 : ℕ) : ℤ) * (N : ℤ) := by
                push_cast at hab ⊢
                linarith
              have : ((m₁ + 1 : ℕ) : ℤ) = ((m₂ + 1 : ℕ) : ℤ) :=
                mul_right_cancel₀ hN_pos.ne' heq
              congr 1; omega⟩
      have hsupp : ∀ k ∉ Set.range e, f k = 0 := by
        intro k hk
        by_contra hne
        apply hk
        have hcond : k ≠ 0 ∧ (N : ℤ) ∣ k := by
          by_contra hc
          exact hne (by simp [f, hc])
        obtain ⟨hk0, q, rfl⟩ := hcond
        have hq0 : q ≠ 0 := fun h => hk0 (by simp [h])
        rcases lt_or_gt_of_ne hq0 with hneg | hpos
        · refine ⟨Sum.inr ((-q).toNat - 1), ?_⟩
          change -((((-q).toNat - 1 + 1 : ℕ) : ℤ) * (N : ℤ)) = (N : ℤ) * q
          have : (((-q).toNat - 1 + 1 : ℕ) : ℤ) = -q := by omega
          rw [this]; ring
        · refine ⟨Sum.inl (q.toNat - 1), ?_⟩
          change (((q.toNat - 1 + 1 : ℕ) : ℤ) * (N : ℤ)) = (N : ℤ) * q
          have : ((q.toNat - 1 + 1 : ℕ) : ℤ) = q := by omega
          rw [this]; ring
      have htsum_eq : ∑' s : ℕ ⊕ ℕ, (f ∘ e) s = ∑' k : ℤ, f k :=
        tsum_eq_tsum_of_hasSum_iff_hasSum (Function.Injective.hasSum_iff e.injective hsupp)
      change (∑' k : ℤ, f k) = _
      rw [← htsum_eq]
      have hsumm_comp : Summable (f ∘ e) := hsumm_lhs.comp_injective e.injective
      rw [(hsumm_comp.comp_injective Sum.inl_injective).tsum_sum
            (hsumm_comp.comp_injective Sum.inr_injective)]
      congr 1
      · refine tsum_congr fun m => ?_
        have hcond : ((m + 1 : ℕ) : ℤ) * (N : ℤ) ≠ 0 ∧
            (N : ℤ) ∣ ((m + 1 : ℕ) : ℤ) * (N : ℤ) :=
          ⟨mul_ne_zero (by positivity) (Nat.cast_ne_zero.mpr hN.ne'), dvd_mul_left _ _⟩
        change ‖if ((m + 1 : ℕ) : ℤ) * (N : ℤ) ≠ 0 ∧ (N : ℤ) ∣ ((m + 1 : ℕ) : ℤ) * (N : ℤ)
            then c (((m + 1 : ℕ) : ℤ) * (N : ℤ)) else 0‖ = _
        rw [ite_eq_left_iff.mpr fun h => absurd hcond h]
      · refine tsum_congr fun m => ?_
        have hcond : -(((m + 1 : ℕ) : ℤ) * (N : ℤ)) ≠ 0 ∧
            (N : ℤ) ∣ -(((m + 1 : ℕ) : ℤ) * (N : ℤ)) :=
          ⟨neg_ne_zero.mpr (mul_ne_zero (by positivity) (Nat.cast_ne_zero.mpr hN.ne')),
           dvd_neg.mpr (dvd_mul_left _ _)⟩
        change ‖if -(((m + 1 : ℕ) : ℤ) * (N : ℤ)) ≠ 0 ∧ (N : ℤ) ∣ -(((m + 1 : ℕ) : ℤ) * (N : ℤ))
            then c (-(((m + 1 : ℕ) : ℤ) * (N : ℤ))) else 0‖ = _
        rw [ite_eq_left_iff.mpr fun h => absurd hcond h]
    rw [hrew]
    refine add_le_add ?_ ?_
    · refine Summable.tsum_le_tsum (fun m => ?_) (by
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hpos_summ
        calc
          ‖c (((m + 1 : ℕ) : ℤ) * (N : ℤ))‖
              ≤ B₀ * Real.exp (-|((((m + 1 : ℕ) : ℤ) * (N : ℤ) : ℤ) : ℝ)| * σ) := hc_decay _
          _ = B₀ * r ^ (m + 1) := by
                dsimp only [r]
                rw [← Real.exp_nat_mul]
                congr 2
                push_cast
                rw [abs_of_nonneg (by positivity)]
                ring) hpos_summ
      calc
        ‖c (((m + 1 : ℕ) : ℤ) * (N : ℤ))‖
            ≤ B₀ * Real.exp (-|((((m + 1 : ℕ) : ℤ) * (N : ℤ) : ℤ) : ℝ)| * σ) := hc_decay _
        _ = B₀ * r ^ (m + 1) := by
              dsimp only [r]
              rw [← Real.exp_nat_mul]
              congr 2
              push_cast
              rw [abs_of_nonneg (by positivity)]
              ring
    · refine Summable.tsum_le_tsum (fun m => ?_) (by
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hpos_summ
        calc
          ‖c (-(((m + 1 : ℕ) : ℤ) * (N : ℤ)))‖
              ≤ B₀ * Real.exp (-|((-(((m + 1 : ℕ) : ℤ) * (N : ℤ)) : ℤ) : ℝ)| * σ) := hc_decay _
          _ = B₀ * r ^ (m + 1) := by
                dsimp only [r]
                rw [← Real.exp_nat_mul]
                congr 2
                push_cast
                rw [abs_neg, abs_of_nonneg (by positivity)]
                ring) hpos_summ
      calc
        ‖c (-(((m + 1 : ℕ) : ℤ) * (N : ℤ)))‖
            ≤ B₀ * Real.exp (-|((-(((m + 1 : ℕ) : ℤ) * (N : ℤ)) : ℤ) : ℝ)| * σ) := hc_decay _
        _ = B₀ * r ^ (m + 1) := by
              dsimp only [r]
              rw [← Real.exp_nat_mul]
              congr 2
              push_cast
              rw [abs_neg, abs_of_nonneg (by positivity)]
              ring
  calc
    ‖trapSum N (fun x => h (x : ℂ)) - circleAvg (fun x => h (x : ℂ))‖
        ≤ ∑' k : ℤ, ‖if k ≠ 0 ∧ (N : ℤ) ∣ k then c k else 0‖ := hdiff_norm
    _ ≤ (∑' m : ℕ, B₀ * r ^ (m + 1)) + (∑' m : ℕ, B₀ * r ^ (m + 1)) := hsplit_Z
    _ = 2 * B₀ * (∑' m : ℕ, r ^ (m + 1)) := by rw [tsum_mul_left]; ring
    _ = 2 * B₀ / (Real.exp ((N : ℝ) * σ) - 1) := by rw [hgeom_sum]; ring

/-- Real-valued corollary of `analytic_trapezoid_error`. -/
theorem analytic_trapezoid_error_real {h : ℂ → ℂ} {hR : ℝ → ℝ} {σ B₀ : ℝ} {N : ℕ}
    (hN : 0 < N) (hσ : 0 < σ)
    (hreal : ∀ x : ℝ, h (x : ℂ) = (hR x : ℂ))
    (hper : ∀ z : ℂ, h (z + (2 * Real.pi : ℝ)) = h z)
    (hdiff : DifferentiableOn ℂ h (closedStrip σ))
    (hbound : ∀ z ∈ closedStrip σ, ‖h z‖ ≤ B₀) :
    |trapSumReal N hR - circleAvgReal hR| ≤
      2 * B₀ / (Real.exp ((N : ℝ) * σ) - 1) := by
  have hC := analytic_trapezoid_error hN hσ hper hdiff hbound
  have hfun : (fun x : ℝ => h (x : ℂ)) = fun x : ℝ => (hR x : ℂ) := funext hreal
  rw [hfun, trapSum_ofReal, circleAvg_ofReal, ← Complex.ofReal_sub, Complex.norm_real] at hC
  exact hC

/-! ### Part 5: Parseval Strip-Norm Monotonicity (Appendix A.4, eq. A.10) -/

/-- Shifted Fourier coefficient identity: for a `2*pi`-periodic function holomorphic on
`closedStrip beta` and `|y| <= beta`, the `k`-th Fourier coefficient of `w ↦ f(w + i*y)`
equals `exp(-k * y) * fourierCoeffOn f k`. -/
lemma fourierCoeffOn_shift_im {f : ℂ → ℂ} {β y : ℝ}
    (hper : ∀ z : ℂ, f (z + (2 * Real.pi : ℝ)) = f z)
    (hdiff : DifferentiableOn ℂ f (closedStrip β))
    (hy : |y| ≤ β) (k : ℤ) :
    fourierCoeffOn two_pi_pos (fun w : ℝ => f ((w : ℂ) + (y : ℂ) * Complex.I)) k =
      Complex.exp (-(k : ℂ) * (y : ℂ)) *
        fourierCoeffOn two_pi_pos (fun w : ℝ => f (w : ℂ)) k := by
  rw [fourierCoeffOn_two_pi_eq, fourierCoeffOn_two_pi_eq]
  let g : ℂ → ℂ := fun z => f z * Complex.exp (-(k : ℂ) * Complex.I * z)
  have hg_per : ∀ z : ℂ, g (z + (2 * Real.pi : ℝ)) = g z := by
    intro z
    dsimp only [g]
    rw [hper z]
    congr 1
    have hexp : -(k : ℂ) * Complex.I * (z + (2 * Real.pi : ℝ)) =
        -(k : ℂ) * Complex.I * z + (-k : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hg_diff : DifferentiableOn ℂ g (closedStrip β) :=
    hdiff.mul (Complex.differentiable_exp.comp
      ((differentiable_const _).mul differentiable_id)).differentiableOn
  have hshift := periodic_contour_shift hg_per hg_diff hy
  have hfac : ∀ w : ℝ,
      g ((w : ℂ) + (y : ℂ) * Complex.I) =
      Complex.exp ((k : ℂ) * (y : ℂ)) *
        (f ((w : ℂ) + (y : ℂ) * Complex.I) * Complex.exp (-(k : ℂ) * Complex.I * (w : ℂ))) := by
    intro w
    dsimp only [g]
    have hexp : -(k : ℂ) * Complex.I * ((w : ℂ) + (y : ℂ) * Complex.I) =
        (k : ℂ) * (y : ℂ) + -(k : ℂ) * Complex.I * (w : ℂ) := by
      have : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination -(k : ℂ) * (y : ℂ) * this
    rw [hexp, Complex.exp_add]
    ring
  have h1 : ∫ w in (0 : ℝ)..(2 * Real.pi),
      f (w : ℂ) * Complex.exp (-(k : ℂ) * Complex.I * (w : ℂ)) =
      Complex.exp ((k : ℂ) * (y : ℂ)) *
        ∫ w in (0 : ℝ)..(2 * Real.pi),
          f ((w : ℂ) + (y : ℂ) * Complex.I) * Complex.exp (-(k : ℂ) * Complex.I * (w : ℂ)) := by
    calc
      ∫ w in (0 : ℝ)..(2 * Real.pi), f (w : ℂ) * Complex.exp (-(k : ℂ) * Complex.I * (w : ℂ))
          = ∫ w in (0 : ℝ)..(2 * Real.pi), g ((w : ℂ) + (y : ℂ) * Complex.I) := hshift
      _ = ∫ w in (0 : ℝ)..(2 * Real.pi),
            Complex.exp ((k : ℂ) * (y : ℂ)) *
              (f ((w : ℂ) + (y : ℂ) * Complex.I) *
                Complex.exp (-(k : ℂ) * Complex.I * (w : ℂ))) :=
            intervalIntegral.integral_congr fun w _ => hfac w
      _ = Complex.exp ((k : ℂ) * (y : ℂ)) * _ := intervalIntegral.integral_const_mul _ _
  rw [h1]
  have hinv : Complex.exp (-(k : ℂ) * (y : ℂ)) * Complex.exp ((k : ℂ) * (y : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    simp
  calc
    ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        ∫ w in (0 : ℝ)..(2 * Real.pi),
          f ((w : ℂ) + (y : ℂ) * Complex.I) * Complex.exp (-(k : ℂ) * Complex.I * (w : ℂ))
        = (Complex.exp (-(k : ℂ) * (y : ℂ)) * Complex.exp ((k : ℂ) * (y : ℂ))) *
            (((2 * Real.pi : ℝ)⁻¹ : ℂ) *
              ∫ w in (0 : ℝ)..(2 * Real.pi),
                f ((w : ℂ) + (y : ℂ) * Complex.I) *
                  Complex.exp (-(k : ℂ) * Complex.I * (w : ℂ))) := by
          rw [hinv, one_mul]
    _ = Complex.exp (-(k : ℂ) * (y : ℂ)) *
          (((2 * Real.pi : ℝ)⁻¹ : ℂ) *
            (Complex.exp ((k : ℂ) * (y : ℂ)) *
              ∫ w in (0 : ℝ)..(2 * Real.pi),
                f ((w : ℂ) + (y : ℂ) * Complex.I) *
                  Complex.exp (-(k : ℂ) * Complex.I * (w : ℂ)))) := by
          ring

/-- Conjugate symmetry of Fourier coefficients for functions real-valued on `R`:
`||c(-k)|| = ||c(k)||`. -/
lemma norm_fourierCoeffOn_neg_of_real {f : ℂ → ℂ} {fR : ℝ → ℝ}
    (hcont : Continuous (fun w : ℝ => f (w : ℂ)))
    (hreal : ∀ x : ℝ, f (x : ℂ) = (fR x : ℂ)) (k : ℤ) :
    ‖fourierCoeffOn two_pi_pos (fun w : ℝ => f (w : ℂ)) (-k)‖ =
      ‖fourierCoeffOn two_pi_pos (fun w : ℝ => f (w : ℂ)) k‖ := by
  have hconj : fourierCoeffOn two_pi_pos (fun w : ℝ => f (w : ℂ)) (-k) =
      starRingEnd ℂ (fourierCoeffOn two_pi_pos (fun w : ℝ => f (w : ℂ)) k) := by
    rw [fourierCoeffOn_two_pi_eq, fourierCoeffOn_two_pi_eq, map_mul]
    have hinv : starRingEnd ℂ (((2 * Real.pi : ℝ) : ℂ)⁻¹) = (((2 * Real.pi : ℝ) : ℂ)⁻¹) := by
      rw [map_inv₀, Complex.conj_ofReal]
    rw [hinv]
    congr 1
    have hint : IntervalIntegrable
        (fun w : ℝ => f (w : ℂ) * Complex.exp (-(k : ℂ) * Complex.I * (w : ℂ)))
        volume 0 (2 * Real.pi) :=
      (hcont.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _
    have hconj_int := (Complex.conjCLE.toContinuousLinearMap).intervalIntegral_comp_comm
      (μ := volume) (a := (0 : ℝ)) (b := 2 * Real.pi) hint
    change _ = (Complex.conjCLE.toContinuousLinearMap) _
    rw [← hconj_int]
    refine intervalIntegral.integral_congr fun w _ => ?_
    change f (w : ℂ) * Complex.exp (-((-k : ℤ) : ℂ) * Complex.I * (w : ℂ)) =
      starRingEnd ℂ (f (w : ℂ) * Complex.exp (-(k : ℂ) * Complex.I * (w : ℂ)))
    rw [hreal w, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    congr 2
    simp [map_mul, Complex.conj_I]
  rw [hconj, Complex.norm_conj]

/-- **Parseval Strip-Norm Monotonicity (Appendix A.4, eq. A.10):**
If `f` is `2*pi`-periodic, holomorphic on `closedStrip beta` (`0 <= beta`), and real-valued on `R`,
then for all `y` with `|y| <= beta`:
  `circleAvgReal (fun w => ||f(w + i*y)||^2) <= circleAvgReal (fun w => ||f(w + i*beta)||^2)`. -/
theorem parseval_strip_norm_mono {f : ℂ → ℂ} {fR : ℝ → ℝ} {β y : ℝ}
    (hβ : 0 ≤ β) (hy : |y| ≤ β)
    (hreal : ∀ x : ℝ, f (x : ℂ) = (fR x : ℂ))
    (hper : ∀ z : ℂ, f (z + (2 * Real.pi : ℝ)) = f z)
    (hdiff : DifferentiableOn ℂ f (closedStrip β)) :
    circleAvgReal (fun w => ‖f ((w : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2) ≤
      circleAvgReal (fun w => ‖f ((w : ℂ) + (β : ℂ) * Complex.I)‖ ^ 2) := by
  let c : ℤ → ℂ := fun k => fourierCoeffOn two_pi_pos (fun w : ℝ => f (w : ℂ)) k
  have hparseval : ∀ t : ℝ, |t| ≤ β →
      HasSum (fun k : ℤ => ‖c k‖ ^ 2 * Real.exp (-2 * (k : ℝ) * t))
        (circleAvgReal (fun w => ‖f ((w : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2)) := by
    intro t ht
    have hcont_t : Continuous (fun w : ℝ => f ((w : ℂ) + (t : ℂ) * Complex.I)) := by
      refine hdiff.continuousOn.comp_continuous
        (Complex.continuous_ofReal.add continuous_const) fun w => ?_
      change |((w : ℂ) + (t : ℂ) * Complex.I).im| ≤ β
      simpa using ht
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
      hcont_t.continuousOn
    have hL2 : MemLp (fun w : ℝ => f ((w : ℂ) + (t : ℂ) * Complex.I)) 2
        (volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))) := by
      refine MemLp.of_bound hcont_t.aestronglyMeasurable B ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
      exact hB w (Set.Ioc_subset_Icc_self hw)
    have hP := hasSum_sq_fourierCoeffOn two_pi_pos hL2
    simp only [sub_zero, smul_eq_mul] at hP
    refine hP.congr_fun fun k => ?_
    rw [fourierCoeffOn_shift_im hper hdiff ht k, norm_mul, mul_pow, mul_comm]
    congr 1
    rw [Complex.norm_exp, sq, ← Real.exp_add]
    congr 1
    simp [Complex.mul_re]
    ring
  have hpair : ∀ t : ℝ, |t| ≤ β →
      HasSum (fun k : ℤ => (‖c k‖ ^ 2 * Real.exp (-2 * (k : ℝ) * t) +
          ‖c (-k)‖ ^ 2 * Real.exp (-2 * ((-k : ℤ) : ℝ) * t)) / 2)
        (circleAvgReal (fun w => ‖f ((w : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2)) := by
    intro t ht
    have h1 := hparseval t ht
    have h2 : HasSum (fun k : ℤ => ‖c (-k)‖ ^ 2 * Real.exp (-2 * ((-k : ℤ) : ℝ) * t))
        (circleAvgReal (fun w => ‖f ((w : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2)) :=
      (Equiv.neg ℤ).hasSum_iff.mpr h1
    have h3 := (h1.add h2).div_const 2
    convert h3 using 1
    ring
  have hPy := hpair y hy
  have hPβ := hpair β (by rw [abs_of_nonneg hβ])
  refine hasSum_le (fun k => ?_) hPy hPβ
  have hcont0 : Continuous (fun w : ℝ => f (w : ℂ)) := by
    refine hdiff.continuousOn.comp_continuous Complex.continuous_ofReal fun w => ?_
    change |((w : ℂ)).im| ≤ β
    simpa using hβ
  have hsym : ‖c (-k)‖ = ‖c k‖ := norm_fourierCoeffOn_neg_of_real hcont0 hreal k
  rw [hsym]
  have hcosh_eq : ∀ t : ℝ,
      (‖c k‖ ^ 2 * Real.exp (-2 * (k : ℝ) * t) +
        ‖c k‖ ^ 2 * Real.exp (-2 * ((-k : ℤ) : ℝ) * t)) / 2 =
      ‖c k‖ ^ 2 * Real.cosh (2 * (k : ℝ) * t) := by
    intro t
    rw [Real.cosh_eq]
    push_cast
    have h1 : -2 * -(k : ℝ) * t = 2 * (k : ℝ) * t := by ring
    have h2 : -2 * (k : ℝ) * t = -(2 * (k : ℝ) * t) := by ring
    rw [h1, h2]
    ring
  rw [hcosh_eq y, hcosh_eq β]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [← Real.cosh_abs (2 * (k : ℝ) * β)]
  apply real_cosh_le_cosh_of_abs_le
  rw [abs_mul, abs_mul (2 * (k : ℝ)) β, abs_of_nonneg hβ]
  exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)

/-- Parseval variance identity on a shifted horizontal line:
if `f` is `2*pi`-periodic, holomorphic on `closedStrip beta`, and `circleAvg f = 1`, then
  `circleAvgReal (fun w => ‖f(w + i*y) - 1‖^2) = circleAvgReal (fun w => ‖f(w + i*y)‖^2) - 1`. -/
theorem parseval_strip_norm_sub_one {f : ℂ → ℂ} {β y : ℝ}
    (hy : |y| ≤ β)
    (hper : ∀ z : ℂ, f (z + (2 * Real.pi : ℝ)) = f z)
    (hdiff : DifferentiableOn ℂ f (closedStrip β))
    (hmean : circleAvg (fun w : ℝ => f (w : ℂ)) = 1) :
    circleAvgReal (fun w => ‖f ((w : ℂ) + (y : ℂ) * Complex.I) - 1‖ ^ 2) =
      circleAvgReal (fun w => ‖f ((w : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2) - 1 := by
  have hshift_mean : circleAvg (fun w : ℝ => f ((w : ℂ) + (y : ℂ) * Complex.I)) = 1 := by
    unfold circleAvg at hmean ⊢
    rw [← periodic_contour_shift hper hdiff hy]
    exact hmean
  have hcont : Continuous (fun w : ℝ => f ((w : ℂ) + (y : ℂ) * Complex.I)) := by
    refine hdiff.continuousOn.comp_continuous
      (Complex.continuous_ofReal.add continuous_const) fun w => ?_
    change |((w : ℂ) + (y : ℂ) * Complex.I).im| ≤ β
    simpa using hy
  have hint_f : IntervalIntegrable (fun w : ℝ => f ((w : ℂ) + (y : ℂ) * Complex.I))
      volume 0 (2 * Real.pi) := hcont.intervalIntegrable _ _
  have hint_norm : IntervalIntegrable (fun w : ℝ => ‖f ((w : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2)
      volume 0 (2 * Real.pi) := (hcont.norm.pow 2).intervalIntegrable _ _
  have hint_re : IntervalIntegrable (fun w : ℝ => (f ((w : ℂ) + (y : ℂ) * Complex.I)).re)
      volume 0 (2 * Real.pi) := (Complex.continuous_re.comp hcont).intervalIntegrable _ _
  have hre_mean : circleAvgReal (fun w : ℝ => (f ((w : ℂ) + (y : ℂ) * Complex.I)).re) = 1 := by
    have hre := congrArg Complex.re hshift_mean
    unfold circleAvg at hre
    have hinv_re : (((2 * Real.pi : ℝ) : ℂ)⁻¹).re = (2 * Real.pi)⁻¹ := by
      rw [← Complex.ofReal_inv, Complex.ofReal_re]
    have hinv_im : (((2 * Real.pi : ℝ) : ℂ)⁻¹).im = 0 := by
      rw [← Complex.ofReal_inv, Complex.ofReal_im]
    have hre_comm : (∫ w in (0 : ℝ)..(2 * Real.pi), f ((w : ℂ) + (y : ℂ) * Complex.I)).re =
        ∫ w in (0 : ℝ)..(2 * Real.pi), (f ((w : ℂ) + (y : ℂ) * Complex.I)).re :=
      (Complex.reCLM.intervalIntegral_comp_comm hint_f).symm
    rw [Complex.mul_re, hinv_re, hinv_im, zero_mul, sub_zero, hre_comm] at hre
    simpa [circleAvgReal] using hre
  have hpt : ∀ w : ℝ, ‖f ((w : ℂ) + (y : ℂ) * Complex.I) - 1‖ ^ 2 =
      ‖f ((w : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 -
        2 * (f ((w : ℂ) + (y : ℂ) * Complex.I)).re + 1 := by
    intro w
    set z := f ((w : ℂ) + (y : ℂ) * Complex.I)
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
    ring
  unfold circleAvgReal
  simp_rw [hpt]
  rw [intervalIntegral.integral_add (hint_norm.sub (hint_re.const_mul 2))
        intervalIntegrable_const,
      intervalIntegral.integral_sub hint_norm (hint_re.const_mul 2),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  unfold circleAvgReal at hre_mean
  have hpi : (2 * Real.pi)⁻¹ * (2 * Real.pi) = 1 := inv_mul_cancel₀ two_pi_pos.ne'
  calc
    (2 * Real.pi)⁻¹ * ((∫ w in (0 : ℝ)..(2 * Real.pi), ‖f ((w : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2) -
        2 * (∫ w in (0 : ℝ)..(2 * Real.pi), (f ((w : ℂ) + (y : ℂ) * Complex.I)).re) +
        2 * Real.pi)
        = (2 * Real.pi)⁻¹ *
            (∫ w in (0 : ℝ)..(2 * Real.pi), ‖f ((w : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2) -
          2 * ((2 * Real.pi)⁻¹ * (∫ w in (0 : ℝ)..(2 * Real.pi),
            (f ((w : ℂ) + (y : ℂ) * Complex.I)).re)) + (2 * Real.pi)⁻¹ * (2 * Real.pi) := by ring
    _ = (2 * Real.pi)⁻¹ * (∫ w in (0 : ℝ)..(2 * Real.pi), ‖f ((w : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2) -
          1 := by rw [hre_mean, hpi]; ring

/-! ### Part 6: Split-Contour Bounds for `Q(z)` and `Q(z)*B(z)` (Appendix A.4, eqs. A.11-A.12) -/

/-- Cauchy-Schwarz inequality for normalized circle averages of continuous complex functions. -/
lemma norm_circleAvg_mul_le_sqrt {u v : ℝ → ℂ} (hu : Continuous u) (hv : Continuous v) :
    ‖circleAvg (fun w => u w * v w)‖ ≤
      Real.sqrt (circleAvgReal (fun w => ‖u w‖ ^ 2) * circleAvgReal (fun w => ‖v w‖ ^ 2)) := by
  have hint_u2 : IntervalIntegrable (fun w => ‖u w‖ ^ 2) volume 0 (2 * Real.pi) :=
    (hu.norm.pow 2).intervalIntegrable _ _
  have hint_v2 : IntervalIntegrable (fun w => ‖v w‖ ^ 2) volume 0 (2 * Real.pi) :=
    (hv.norm.pow 2).intervalIntegrable _ _
  have hint_uv : IntervalIntegrable (fun w => ‖u w‖ * ‖v w‖) volume 0 (2 * Real.pi) :=
    (hu.norm.mul hv.norm).intervalIntegrable _ _
  have hA_nn : 0 ≤ circleAvgReal (fun w => ‖u w‖ ^ 2) := by
    unfold circleAvgReal
    exact mul_nonneg (inv_nonneg.mpr two_pi_pos.le)
      (intervalIntegral.integral_nonneg two_pi_pos.le fun w _ => sq_nonneg _)
  have hB_nn : 0 ≤ circleAvgReal (fun w => ‖v w‖ ^ 2) := by
    unfold circleAvgReal
    exact mul_nonneg (inv_nonneg.mpr two_pi_pos.le)
      (intervalIntegral.integral_nonneg two_pi_pos.le fun w _ => sq_nonneg _)
  -- Elementary AM-GM / quadratic discriminant proof of Cauchy-Schwarz:
  -- For all `t > 0`, `2 * int |u|*|v| <= t * int |u|^2 + t^{-1} * int |v|^2`.
  have hcs_sq : (circleAvgReal (fun w => ‖u w‖ * ‖v w‖)) ^ 2 ≤
      circleAvgReal (fun w => ‖u w‖ ^ 2) * circleAvgReal (fun w => ‖v w‖ ^ 2) := by
    have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * circleAvgReal (fun w => ‖u w‖ ^ 2) -
        2 * t * circleAvgReal (fun w => ‖u w‖ * ‖v w‖) +
        circleAvgReal (fun w => ‖v w‖ ^ 2) := by
      intro t
      have hnonneg : 0 ≤ circleAvgReal (fun w => (t * ‖u w‖ - ‖v w‖) ^ 2) := by
        unfold circleAvgReal
        exact mul_nonneg (inv_nonneg.mpr two_pi_pos.le)
          (intervalIntegral.integral_nonneg two_pi_pos.le fun w _ => sq_nonneg _)
      have hexp : circleAvgReal (fun w => (t * ‖u w‖ - ‖v w‖) ^ 2) =
          t ^ 2 * circleAvgReal (fun w => ‖u w‖ ^ 2) -
          2 * t * circleAvgReal (fun w => ‖u w‖ * ‖v w‖) +
          circleAvgReal (fun w => ‖v w‖ ^ 2) := by
        unfold circleAvgReal
        have hpt : (fun w => (t * ‖u w‖ - ‖v w‖) ^ 2) =
            fun w => (t ^ 2 * ‖u w‖ ^ 2 - 2 * t * (‖u w‖ * ‖v w‖)) + ‖v w‖ ^ 2 := by
          funext w; ring
        rw [hpt, intervalIntegral.integral_add
              ((hint_u2.const_mul (t ^ 2)).sub (hint_uv.const_mul (2 * t))) hint_v2,
            intervalIntegral.integral_sub (hint_u2.const_mul (t ^ 2)) (hint_uv.const_mul (2 * t)),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        ring
      linarith
    by_cases hA0 : circleAvgReal (fun w => ‖u w‖ ^ 2) = 0
    · by_contra hgt
      push Not at hgt
      rw [hA0, zero_mul] at hgt
      have hM_ne : circleAvgReal (fun w => ‖u w‖ * ‖v w‖) ≠ 0 := by
        intro h0; rw [h0, zero_pow (by norm_num)] at hgt; linarith
      have hM_pos : 0 < circleAvgReal (fun w => ‖u w‖ * ‖v w‖) := by
        have hnn : 0 ≤ circleAvgReal (fun w => ‖u w‖ * ‖v w‖) := by
          unfold circleAvgReal
          exact mul_nonneg (inv_nonneg.mpr two_pi_pos.le)
            (intervalIntegral.integral_nonneg two_pi_pos.le fun w _ =>
              mul_nonneg (norm_nonneg _) (norm_nonneg _))
        exact lt_of_le_of_ne hnn hM_ne.symm
      have hbad := hquad ((circleAvgReal (fun w => ‖v w‖ ^ 2) + 1) /
        (2 * circleAvgReal (fun w => ‖u w‖ * ‖v w‖)))
      rw [hA0, mul_zero, zero_sub] at hbad
      have hcancel : 2 * ((circleAvgReal (fun w => ‖v w‖ ^ 2) + 1) /
          (2 * circleAvgReal (fun w => ‖u w‖ * ‖v w‖))) *
          circleAvgReal (fun w => ‖u w‖ * ‖v w‖) =
          circleAvgReal (fun w => ‖v w‖ ^ 2) + 1 := by
        field_simp [hM_pos.ne']
      linarith
    · have hA_pos : 0 < circleAvgReal (fun w => ‖u w‖ ^ 2) :=
        lt_of_le_of_ne hA_nn (Ne.symm hA0)
      have hmin := hquad (circleAvgReal (fun w => ‖u w‖ * ‖v w‖) /
        circleAvgReal (fun w => ‖u w‖ ^ 2))
      have hsimp : (circleAvgReal (fun w => ‖u w‖ * ‖v w‖) /
            circleAvgReal (fun w => ‖u w‖ ^ 2)) ^ 2 *
          circleAvgReal (fun w => ‖u w‖ ^ 2) -
          2 * (circleAvgReal (fun w => ‖u w‖ * ‖v w‖) /
            circleAvgReal (fun w => ‖u w‖ ^ 2)) *
          circleAvgReal (fun w => ‖u w‖ * ‖v w‖) +
          circleAvgReal (fun w => ‖v w‖ ^ 2) =
          (circleAvgReal (fun w => ‖u w‖ ^ 2) * circleAvgReal (fun w => ‖v w‖ ^ 2) -
            (circleAvgReal (fun w => ‖u w‖ * ‖v w‖)) ^ 2) /
          circleAvgReal (fun w => ‖u w‖ ^ 2) := by
        field_simp [hA_pos.ne']; ring
      rw [hsimp, div_nonneg_iff] at hmin
      rcases hmin with ⟨hnum, _⟩ | ⟨_, hneg⟩
      · linarith
      · linarith
  have htri : ‖circleAvg (fun w => u w * v w)‖ ≤ circleAvgReal (fun w => ‖u w‖ * ‖v w‖) := by
    unfold circleAvg circleAvgReal
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg two_pi_pos.le]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr two_pi_pos.le)
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun w => u w * v w) two_pi_pos.le
    simpa only [norm_mul] using h1
  exact htri.trans (Real.le_sqrt_of_sq_le hcs_sq)

/-- Translation invariance of `circleAvgReal` for `2*pi`-periodic continuous functions. -/
lemma circleAvgReal_shift {h : ℝ → ℝ} (hper : Function.Periodic h (2 * Real.pi)) (x : ℝ) :
    circleAvgReal (fun w => h (x + w)) = circleAvgReal h := by
  unfold circleAvgReal
  congr 1
  have h1 : (∫ w in (0 : ℝ)..(2 * Real.pi), h (x + w)) =
      ∫ t in (x + 0)..(x + 2 * Real.pi), h t :=
    intervalIntegral.integral_comp_add_left h x (a := 0) (b := 2 * Real.pi)
  rw [h1, add_zero]
  simpa only [zero_add] using hper.intervalIntegral_add_eq x 0

/-- **Split-Contour `Q(z)` Bound (Appendix A.4, eq. A.11):**
For entire `2*pi`-periodic `f, g` real-valued on `R` with mean `1`, and `|Im z| <= 2*beta`:
  `||circleAvg (fun w => f (z + w) * g w) - 1|| <= sqrt((nf2 - 1) * (ng2 - 1))`. -/
theorem split_contour_Q_bound {f g : ℂ → ℂ} {fR gR : ℝ → ℝ} {β nf2 ng2 : ℝ}
    (hβ : 0 ≤ β)
    (hf_real : ∀ x : ℝ, f (x : ℂ) = (fR x : ℂ))
    (hg_real : ∀ x : ℝ, g (x : ℂ) = (gR x : ℂ))
    (hf_per : ∀ z : ℂ, f (z + (2 * Real.pi : ℝ)) = f z)
    (hg_per : ∀ z : ℂ, g (z + (2 * Real.pi : ℝ)) = g z)
    (hf_diff : Differentiable ℂ f)
    (hg_diff : Differentiable ℂ g)
    (hf_mean : circleAvg (fun w : ℝ => f (w : ℂ)) = 1)
    (hg_mean : circleAvg (fun w : ℝ => g (w : ℂ)) = 1)
    (hnf2 : circleAvgReal (fun w => ‖f ((w : ℂ) + (β : ℂ) * Complex.I)‖ ^ 2) ≤ nf2)
    (hng2 : circleAvgReal (fun w => ‖g ((w : ℂ) + (β : ℂ) * Complex.I)‖ ^ 2) ≤ ng2)
    {z : ℂ} (hz : |z.im| ≤ 2 * β) :
    ‖circleAvg (fun w : ℝ => f (z + (w : ℂ)) * g (w : ℂ)) - 1‖ ≤
      Real.sqrt ((nf2 - 1) * (ng2 - 1)) := by
  let x : ℝ := z.re
  let y : ℝ := z.im
  have hz_eq : z = (x : ℂ) + (y : ℂ) * Complex.I := (Complex.re_add_im z).symm
  have hy2 : |y / 2| ≤ β := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hy2_neg : |-(y / 2)| ≤ β := by rwa [abs_neg]
  -- Contour shift `w -> w - i*(y/2)` for `w ↦ f(z + w) * g(w)`:
  let h : ℂ → ℂ := fun ζ => f (z + ζ) * g ζ
  have hh_per : ∀ ζ : ℂ, h (ζ + (2 * Real.pi : ℝ)) = h ζ := by
    intro ζ; dsimp only [h]
    rw [show z + (ζ + (2 * Real.pi : ℝ)) = (z + ζ) + (2 * Real.pi : ℝ) by ring, hf_per, hg_per]
  have hh_diff : DifferentiableOn ℂ h (closedStrip β) :=
    ((hf_diff.comp (differentiable_const z |>.add differentiable_id)).mul hg_diff).differentiableOn
  have hQ_shift : circleAvg (fun w : ℝ => f (z + (w : ℂ)) * g (w : ℂ)) =
      circleAvg (fun w : ℝ =>
        f (((x + w : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * Complex.I) *
        g ((w : ℂ) + ((-(y / 2) : ℝ) : ℂ) * Complex.I)) := by
    unfold circleAvg
    congr 1
    rw [periodic_contour_shift hh_per hh_diff hy2_neg]
    refine intervalIntegral.integral_congr fun w _ => ?_
    dsimp only [h]
    have harg : z + ((w : ℂ) + ((-(y / 2) : ℝ) : ℂ) * Complex.I) =
        ((x + w : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * Complex.I := by
      rw [hz_eq]; push_cast; ring
    rw [harg]
  -- Let `u(w) = f(x + w + i*y/2) - 1` and `v(w) = g(w - i*y/2) - 1`.
  let u : ℝ → ℂ := fun w => f (((x + w : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * Complex.I) - 1
  let v : ℝ → ℂ := fun w => g ((w : ℂ) + ((-(y / 2) : ℝ) : ℂ) * Complex.I) - 1
  have hu_cont : Continuous u :=
    (hf_diff.continuous.comp
      ((Complex.continuous_ofReal.comp
        (continuous_const.add continuous_id)).add continuous_const)).sub
      continuous_const
  have hv_cont : Continuous v :=
    (hg_diff.continuous.comp (Complex.continuous_ofReal.add continuous_const)).sub continuous_const
  -- Show `circleAvg u = 0` and `circleAvg v = 0`:
  have hmean_fshift : circleAvg (fun w : ℝ =>
      f (((x + w : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * Complex.I)) = 1 := by
    unfold circleAvg at hf_mean ⊢
    have hper_x : Function.Periodic (fun w : ℝ => f ((w : ℂ) + ((y / 2 : ℝ) : ℂ) * Complex.I))
        (2 * Real.pi) := fun w => by
      dsimp only
      have : ((w + 2 * Real.pi : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * Complex.I =
          ((w : ℂ) + ((y / 2 : ℝ) : ℂ) * Complex.I) + (2 * Real.pi : ℝ) := by push_cast; ring
      rw [this, hf_per]
    have htrans : (∫ w in (0 : ℝ)..(2 * Real.pi),
        f (((x + w : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * Complex.I)) =
        ∫ w in (0 : ℝ)..(2 * Real.pi), f ((w : ℂ) + ((y / 2 : ℝ) : ℂ) * Complex.I) := by
      have h1 := intervalIntegral.integral_comp_add_left
        (fun t : ℝ => f ((t : ℂ) + ((y / 2 : ℝ) : ℂ) * Complex.I)) x (a := 0) (b := 2 * Real.pi)
      rw [add_zero] at h1
      exact h1.trans (by simpa only [zero_add] using hper_x.intervalIntegral_add_eq x 0)
    rw [htrans, ← periodic_contour_shift hf_per hf_diff.differentiableOn hy2]
    exact hf_mean
  have hmean_gshift :
      circleAvg (fun w : ℝ => g ((w : ℂ) + ((-(y / 2) : ℝ) : ℂ) * Complex.I)) = 1 := by
    unfold circleAvg at hg_mean ⊢
    rw [← periodic_contour_shift hg_per hg_diff.differentiableOn hy2_neg]
    exact hg_mean
  -- Identity `circleAvg (f_shift * g_shift) - 1 = circleAvg (u * v)`:
  have hsub_eq : circleAvg (fun w : ℝ =>
      f (((x + w : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * Complex.I) *
      g ((w : ℂ) + ((-(y / 2) : ℝ) : ℂ) * Complex.I)) - 1 =
      circleAvg (fun w => u w * v w) := by
    let Fw : ℝ → ℂ := fun w => f (((x + w : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * Complex.I)
    let Gw : ℝ → ℂ := fun w => g ((w : ℂ) + ((-(y / 2) : ℝ) : ℂ) * Complex.I)
    have hpt : ∀ w : ℝ, u w * v w = (Fw w * Gw w - Fw w) - (Gw w - 1) := by
      intro w; dsimp only [u, v, Fw, Gw]; ring
    have hf_cont : Continuous Fw :=
      hf_diff.continuous.comp
        ((Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).add continuous_const)
    have hg_cont : Continuous Gw :=
      hg_diff.continuous.comp (Complex.continuous_ofReal.add continuous_const)
    have hFG_int : IntervalIntegrable (fun w => Fw w * Gw w) volume 0 (2 * Real.pi) :=
      (hf_cont.mul hg_cont).intervalIntegrable _ _
    have hF_int : IntervalIntegrable Fw volume 0 (2 * Real.pi) := hf_cont.intervalIntegrable _ _
    have hG_int : IntervalIntegrable Gw volume 0 (2 * Real.pi) := hg_cont.intervalIntegrable _ _
    unfold circleAvg at hmean_fshift hmean_gshift ⊢
    simp_rw [hpt]
    rw [intervalIntegral.integral_sub (hFG_int.sub hF_int) (hG_int.sub intervalIntegrable_const),
        intervalIntegral.integral_sub hFG_int hF_int,
        intervalIntegral.integral_sub hG_int intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one]
    have hpi : ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ((2 * Real.pi : ℝ) : ℂ) = 1 := by
      exact_mod_cast inv_mul_cancel₀ two_pi_pos.ne'
    change ((2 * Real.pi : ℝ)⁻¹ : ℂ) * (∫ w in (0 : ℝ)..(2 * Real.pi), Fw w * Gw w) - 1 = _
    have hFm : ((2 * Real.pi : ℝ)⁻¹ : ℂ) * (∫ w in (0 : ℝ)..(2 * Real.pi), Fw w) = 1 := hmean_fshift
    have hGm : ((2 * Real.pi : ℝ)⁻¹ : ℂ) * (∫ w in (0 : ℝ)..(2 * Real.pi), Gw w) = 1 := hmean_gshift
    linear_combination hFm + hGm - hpi
  rw [hQ_shift, hsub_eq]
  -- Bound `circleAvgReal ||u||^2 <= nf2 - 1` and `circleAvgReal ||v||^2 <= ng2 - 1`:
  have hu2_le : circleAvgReal (fun w => ‖u w‖ ^ 2) ≤ nf2 - 1 := by
    have hper_u : Function.Periodic
        (fun w : ℝ => ‖f ((w : ℂ) + ((y / 2 : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2)
        (2 * Real.pi) := fun w => by
      dsimp only
      have : ((w + 2 * Real.pi : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * Complex.I =
          ((w : ℂ) + ((y / 2 : ℝ) : ℂ) * Complex.I) + (2 * Real.pi : ℝ) := by push_cast; ring
      rw [this, hf_per]
    have htr : circleAvgReal (fun w => ‖u w‖ ^ 2) =
        circleAvgReal (fun w => ‖f ((w : ℂ) + ((y / 2 : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2) :=
      circleAvgReal_shift hper_u x
    rw [htr, parseval_strip_norm_sub_one hy2 hf_per hf_diff.differentiableOn hf_mean]
    have hmono := parseval_strip_norm_mono hβ hy2 hf_real hf_per hf_diff.differentiableOn
    linarith
  have hv2_le : circleAvgReal (fun w => ‖v w‖ ^ 2) ≤ ng2 - 1 := by
    change circleAvgReal (fun w => ‖g ((w : ℂ) + ((-(y / 2) : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2) ≤ _
    rw [parseval_strip_norm_sub_one hy2_neg hg_per hg_diff.differentiableOn hg_mean]
    have hmono := parseval_strip_norm_mono hβ hy2_neg hg_real hg_per hg_diff.differentiableOn
    linarith
  have hu2_nn : 0 ≤ circleAvgReal (fun w => ‖u w‖ ^ 2) := by
    unfold circleAvgReal
    exact mul_nonneg (inv_nonneg.mpr two_pi_pos.le)
      (intervalIntegral.integral_nonneg two_pi_pos.le fun _ _ => sq_nonneg _)
  have hv2_nn : 0 ≤ circleAvgReal (fun w => ‖v w‖ ^ 2) := by
    unfold circleAvgReal
    exact mul_nonneg (inv_nonneg.mpr two_pi_pos.le)
      (intervalIntegral.integral_nonneg two_pi_pos.le fun _ _ => sq_nonneg _)
  calc
    ‖circleAvg (fun w => u w * v w)‖
        ≤ Real.sqrt (circleAvgReal (fun w => ‖u w‖ ^ 2) * circleAvgReal (fun w => ‖v w‖ ^ 2)) :=
          norm_circleAvg_mul_le_sqrt hu_cont hv_cont
    _ ≤ Real.sqrt ((nf2 - 1) * (ng2 - 1)) :=
          Real.sqrt_le_sqrt (mul_le_mul hu2_le hv2_le hv2_nn (hu2_nn.trans hu2_le))

/-- **Split-Contour `Q(z)*B(z)` Bound (Appendix A.4, eq. A.12):**
For entire `2*pi`-periodic `f, g, r, s`, real-valued `f, g` on `R`, `|Im z| <= 2*beta`:
  `‖circleAvg (fun w => f(z+w)*g(w)*(r(z+w)+s(w)-C0))‖ <= sqrt(nf2 * ng2) * (R_b + S_b + |C0|)`. -/
theorem split_contour_QB_bound {f g r s : ℂ → ℂ} {fR gR : ℝ → ℝ}
    {β nf2 ng2 R_b S_b C₀ : ℝ}
    (hβ : 0 ≤ β) (hR : 0 ≤ R_b) (hS : 0 ≤ S_b)
    (hf_real : ∀ x : ℝ, f (x : ℂ) = (fR x : ℂ))
    (hg_real : ∀ x : ℝ, g (x : ℂ) = (gR x : ℂ))
    (hf_per : ∀ z : ℂ, f (z + (2 * Real.pi : ℝ)) = f z)
    (hg_per : ∀ z : ℂ, g (z + (2 * Real.pi : ℝ)) = g z)
    (hr_per : ∀ z : ℂ, r (z + (2 * Real.pi : ℝ)) = r z)
    (hs_per : ∀ z : ℂ, s (z + (2 * Real.pi : ℝ)) = s z)
    (hf_diff : Differentiable ℂ f)
    (hg_diff : Differentiable ℂ g)
    (hr_diff : Differentiable ℂ r)
    (hs_diff : Differentiable ℂ s)
    (hr_bound : ∀ ζ ∈ closedStrip β, ‖r ζ‖ ≤ R_b)
    (hs_bound : ∀ ζ ∈ closedStrip β, ‖s ζ‖ ≤ S_b)
    (hnf2 : circleAvgReal (fun w => ‖f ((w : ℂ) + (β : ℂ) * Complex.I)‖ ^ 2) ≤ nf2)
    (hng2 : circleAvgReal (fun w => ‖g ((w : ℂ) + (β : ℂ) * Complex.I)‖ ^ 2) ≤ ng2)
    {z : ℂ} (hz : |z.im| ≤ 2 * β) :
    ‖circleAvg (fun w : ℝ =>
        f (z + (w : ℂ)) * g (w : ℂ) * (r (z + (w : ℂ)) + s (w : ℂ) - (C₀ : ℂ)))‖ ≤
      Real.sqrt (nf2 * ng2) * (R_b + S_b + |C₀|) := by
  let x : ℝ := z.re
  let y : ℝ := z.im
  have hz_eq : z = (x : ℂ) + (y : ℂ) * Complex.I := (Complex.re_add_im z).symm
  have hy2 : |y / 2| ≤ β := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hy2_neg : |-(y / 2)| ≤ β := by rwa [abs_neg]
  let h : ℂ → ℂ := fun ζ => f (z + ζ) * g ζ * (r (z + ζ) + s ζ - (C₀ : ℂ))
  have hh_per : ∀ ζ : ℂ, h (ζ + (2 * Real.pi : ℝ)) = h ζ := by
    intro ζ; dsimp only [h]
    rw [show z + (ζ + (2 * Real.pi : ℝ)) = (z + ζ) + (2 * Real.pi : ℝ) by ring,
      hf_per, hg_per, hr_per, hs_per]
  have hh_diff : DifferentiableOn ℂ h (closedStrip β) := by
    have h1 := hf_diff.comp (differentiable_const z |>.add differentiable_id)
    have h2 := hr_diff.comp (differentiable_const z |>.add differentiable_id)
    exact ((h1.mul hg_diff).mul ((h2.add hs_diff).sub (differentiable_const _))).differentiableOn
  have hshift : circleAvg (fun w : ℝ => h (w : ℂ)) =
      circleAvg (fun w : ℝ =>
        f (((x + w : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * Complex.I) *
        g ((w : ℂ) + ((-(y / 2) : ℝ) : ℂ) * Complex.I) *
        (r (((x + w : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * Complex.I) +
         s ((w : ℂ) + ((-(y / 2) : ℝ) : ℂ) * Complex.I) - (C₀ : ℂ))) := by
    unfold circleAvg
    congr 1
    rw [periodic_contour_shift hh_per hh_diff hy2_neg]
    refine intervalIntegral.integral_congr fun w _ => ?_
    dsimp only [h]
    have harg : z + ((w : ℂ) + ((-(y / 2) : ℝ) : ℂ) * Complex.I) =
        ((x + w : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * Complex.I := by
      rw [hz_eq]; push_cast; ring
    rw [harg]
  change ‖circleAvg (fun w : ℝ => h (w : ℂ))‖ ≤ _
  rw [hshift]
  set M : ℝ := R_b + S_b + |C₀|
  have hM_nn : 0 ≤ M := by positivity
  let u : ℝ → ℂ := fun w => f (((x + w : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * Complex.I)
  let v : ℝ → ℂ := fun w => g ((w : ℂ) + ((-(y / 2) : ℝ) : ℂ) * Complex.I) *
    (r (((x + w : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * Complex.I) +
     s ((w : ℂ) + ((-(y / 2) : ℝ) : ℂ) * Complex.I) - (C₀ : ℂ))
  have hu_cont : Continuous u :=
    hf_diff.continuous.comp
      ((Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).add continuous_const)
  have hv_cont : Continuous v := by
    have h1 : Continuous (fun w : ℝ => g ((w : ℂ) + ((-(y / 2) : ℝ) : ℂ) * Complex.I)) :=
      hg_diff.continuous.comp (Complex.continuous_ofReal.add continuous_const)
    have h2 : Continuous (fun w : ℝ =>
        r (((x + w : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * Complex.I)) :=
      hr_diff.continuous.comp
        ((Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).add continuous_const)
    have h3 : Continuous (fun w : ℝ => s ((w : ℂ) + ((-(y / 2) : ℝ) : ℂ) * Complex.I)) :=
      hs_diff.continuous.comp (Complex.continuous_ofReal.add continuous_const)
    exact h1.mul ((h2.add h3).sub continuous_const)
  have hrew : (fun w : ℝ =>
      f (((x + w : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * Complex.I) *
      g ((w : ℂ) + ((-(y / 2) : ℝ) : ℂ) * Complex.I) *
      (r (((x + w : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * Complex.I) +
       s ((w : ℂ) + ((-(y / 2) : ℝ) : ℂ) * Complex.I) - (C₀ : ℂ))) =
      fun w => u w * v w := by
    funext w; dsimp only [u, v]; ring
  rw [hrew]
  have hu2_le : circleAvgReal (fun w => ‖u w‖ ^ 2) ≤ nf2 := by
    have hper_u : Function.Periodic (fun w : ℝ => ‖f ((w : ℂ) + ((y / 2 : ℝ) : ℂ) * Complex.I)‖ ^ 2)
        (2 * Real.pi) := fun w => by
      dsimp only
      have : ((w + 2 * Real.pi : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * Complex.I =
          ((w : ℂ) + ((y / 2 : ℝ) : ℂ) * Complex.I) + (2 * Real.pi : ℝ) := by push_cast; ring
      rw [this, hf_per]
    have htr : circleAvgReal (fun w => ‖u w‖ ^ 2) =
        circleAvgReal (fun w => ‖f ((w : ℂ) + ((y / 2 : ℝ) : ℂ) * Complex.I)‖ ^ 2) :=
      circleAvgReal_shift hper_u x
    rw [htr]
    exact (parseval_strip_norm_mono hβ hy2 hf_real hf_per hf_diff.differentiableOn).trans hnf2
  have hv2_le : circleAvgReal (fun w => ‖v w‖ ^ 2) ≤ ng2 * M ^ 2 := by
    have hpt : ∀ w : ℝ, ‖v w‖ ^ 2 ≤
        ‖g ((w : ℂ) + ((-(y / 2) : ℝ) : ℂ) * Complex.I)‖ ^ 2 * M ^ 2 := by
      intro w
      dsimp only [v]
      rw [norm_mul, mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have htri : ‖r (((x + w : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * Complex.I) +
          s ((w : ℂ) + ((-(y / 2) : ℝ) : ℂ) * Complex.I) - (C₀ : ℂ)‖ ≤ M := by
        have hmem1 : (((x + w : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * Complex.I) ∈ closedStrip β := by
          change |((((x + w : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * Complex.I)).im| ≤ β
          simpa using hy2
        have hmem2 : ((w : ℂ) + ((-(y / 2) : ℝ) : ℂ) * Complex.I) ∈ closedStrip β := by
          change |(((w : ℂ) + ((-(y / 2) : ℝ) : ℂ) * Complex.I)).im| ≤ β
          simpa using hy2_neg
        calc
          _ ≤ ‖r (((x + w : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * Complex.I) +
                s ((w : ℂ) + ((-(y / 2) : ℝ) : ℂ) * Complex.I)‖ + ‖(C₀ : ℂ)‖ := norm_sub_le _ _
          _ ≤ ‖r (((x + w : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * Complex.I)‖ +
                ‖s ((w : ℂ) + ((-(y / 2) : ℝ) : ℂ) * Complex.I)‖ + |C₀| := by
                rw [Complex.norm_real, Real.norm_eq_abs]
                linarith [norm_add_le
                  (r (((x + w : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * Complex.I))
                  (s ((w : ℂ) + ((-(y / 2) : ℝ) : ℂ) * Complex.I))]
          _ ≤ R_b + S_b + |C₀| := by linarith [hr_bound _ hmem1, hs_bound _ hmem2]
      exact pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hmono_int : circleAvgReal (fun w => ‖v w‖ ^ 2) ≤
        circleAvgReal (fun w => ‖g ((w : ℂ) + ((-(y / 2) : ℝ) : ℂ) * Complex.I)‖ ^ 2) * M ^ 2 := by
      unfold circleAvgReal
      rw [mul_assoc, ← intervalIntegral.integral_mul_const]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr two_pi_pos.le)
      exact intervalIntegral.integral_mono_on two_pi_pos.le
        (hv_cont.norm.pow 2 |>.intervalIntegrable _ _)
        (((hg_diff.continuous.comp
          (Complex.continuous_ofReal.add continuous_const)).norm.pow 2 |>.mul
          continuous_const).intervalIntegrable _ _)
        fun w _ => hpt w
    have hg_mono := (parseval_strip_norm_mono hβ hy2_neg hg_real hg_per
      hg_diff.differentiableOn).trans hng2
    exact hmono_int.trans (mul_le_mul_of_nonneg_right hg_mono (sq_nonneg M))
  have hu2_nn : 0 ≤ circleAvgReal (fun w => ‖u w‖ ^ 2) := by
    unfold circleAvgReal
    exact mul_nonneg (inv_nonneg.mpr two_pi_pos.le)
      (intervalIntegral.integral_nonneg two_pi_pos.le fun _ _ => sq_nonneg _)
  have hv2_nn : 0 ≤ circleAvgReal (fun w => ‖v w‖ ^ 2) := by
    unfold circleAvgReal
    exact mul_nonneg (inv_nonneg.mpr two_pi_pos.le)
      (intervalIntegral.integral_nonneg two_pi_pos.le fun _ _ => sq_nonneg _)
  have hnf2_nn : 0 ≤ nf2 := hu2_nn.trans hu2_le
  have hng2_nn : 0 ≤ ng2 := by
    have : 0 ≤ circleAvgReal (fun w => ‖g ((w : ℂ) + (β : ℂ) * Complex.I)‖ ^ 2) := by
      unfold circleAvgReal
      exact mul_nonneg (inv_nonneg.mpr two_pi_pos.le)
        (intervalIntegral.integral_nonneg two_pi_pos.le fun _ _ => sq_nonneg _)
    exact this.trans hng2
  calc
    ‖circleAvg (fun w => u w * v w)‖
        ≤ Real.sqrt (circleAvgReal (fun w => ‖u w‖ ^ 2) * circleAvgReal (fun w => ‖v w‖ ^ 2)) :=
          norm_circleAvg_mul_le_sqrt hu_cont hv_cont
    _ ≤ Real.sqrt (nf2 * (ng2 * M ^ 2)) :=
          Real.sqrt_le_sqrt (mul_le_mul hu2_le hv2_le hv2_nn hnf2_nn)
    _ = Real.sqrt ((nf2 * ng2) * M ^ 2) := by ring_nf
    _ = Real.sqrt (nf2 * ng2) * M := by
          rw [Real.sqrt_mul (mul_nonneg hnf2_nn hng2_nn), Real.sqrt_sq hM_nn]

/-! ### Part 7: Parametric Holomorphicity of Circle Convolutions & Riemann-Sum Error -/

/-- If `F : C -> R -> C` is continuous in `(z, w)` and for every `w in [0, 2*pi]`, `z ↦ F z w`
is entire with `z`-derivative `F' z w` continuous on `C × R`, then `circleAvg (F ·)` is entire! -/
theorem differentiable_circleAvg_param {F F' : ℂ → ℝ → ℂ}
    (hF_cont : Continuous (fun p : ℂ × ℝ => F p.1 p.2))
    (hF'_cont : Continuous (fun p : ℂ × ℝ => F' p.1 p.2))
    (hderiv : ∀ (z : ℂ) (w : ℝ), HasDerivAt (fun ζ => F ζ w) (F' z w) z) :
    Differentiable ℂ (fun z => circleAvg (fun w => F z w)) := by
  intro z₀
  unfold circleAvg
  refine (differentiableAt_const _).mul ?_
  -- Bound `||F' z w||` on the compact set `closedBall z₀ 1 × [0, 2*pi]`:
  have hcomp : IsCompact (Metric.closedBall z₀ 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
    (isCompact_closedBall z₀ 1).prod isCompact_Icc
  obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn hF'_cont.continuousOn
  have hhasDeriv : HasDerivAt (fun z => ∫ w in (0 : ℝ)..(2 * Real.pi), F z w)
      (∫ w in (0 : ℝ)..(2 * Real.pi), F' z₀ w) z₀ := by
    have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume) (x₀ := z₀) (a := (0 : ℝ)) (b := 2 * Real.pi) (s := Metric.ball z₀ 1)
      (F := F) (F' := F') (bound := fun _ => max B 0)
      (Metric.ball_mem_nhds z₀ zero_lt_one)
      (Filter.Eventually.of_forall fun z =>
        (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      ((hF_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      ((hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun w hw => by
        intro z hz
        have hwIcc : w ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
          rw [Set.uIoc_of_le two_pi_pos.le] at hw
          exact ⟨hw.1.le, hw.2⟩
        have hpair : (z, w) ∈ Metric.closedBall z₀ 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi) :=
          ⟨Metric.ball_subset_closedBall hz, hwIcc⟩
        exact (hB (z, w) hpair).trans (le_max_left B 0))
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun w _ z _ => hderiv z w)
    exact hmain.2
  exact hhasDeriv.differentiableAt

/-- Elementary Riemann-sum convergence bound for Lemma 3.2:
if `h : R -> R` is continuous and `L`-Lipschitz on `[0, 2*pi]`, then for every `P >= 1`:
  `|trapSumReal P h - circleAvgReal h| <= 2 * pi * L / P`. -/
theorem riemann_sum_lipschitz_error {h : ℝ → ℝ} {L : ℝ} {P : ℕ} (hP : 0 < P) (hL : 0 ≤ L)
    (hcont : Continuous h)
    (hlip : ∀ x y : ℝ, |h x - h y| ≤ L * |x - y|) :
    |trapSumReal P h - circleAvgReal h| ≤ 2 * Real.pi * L / (P : ℝ) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  let step : ℝ := 2 * Real.pi / (P : ℝ)
  have hstep_pos : 0 < step := div_pos two_pi_pos hP_pos
  -- Split `int_0^{2*pi} h(x) dx = sum_{j < P} int_{j*step}^{(j+1)*step} h(x) dx`:
  have hsplit : ∫ x in (0 : ℝ)..(2 * Real.pi), h x =
      ∑ j ∈ Finset.range P, ∫ x in ((j : ℝ) * step)..(((j + 1 : ℕ) : ℝ) * step), h x := by
    have h0 : ((0 : ℕ) : ℝ) * step = 0 := by simp
    have hEnd : ((P : ℕ) : ℝ) * step = 2 * Real.pi := by
      dsimp only [step]; field_simp [hP_pos.ne']
    rw [← h0, ← hEnd]
    exact (intervalIntegral.sum_integral_adjacent_intervals (a := fun j : ℕ => (j : ℝ) * step)
      fun j _ => hcont.intervalIntegrable _ _).symm
  -- Rewrite `trapSumReal P h` as `(2*pi)⁻¹ * sum_{j < P} int_{j*step}^{(j+1)*step} h(j*step) dx`:
  have htrap_eq : trapSumReal P h =
      (2 * Real.pi)⁻¹ * ∑ j ∈ Finset.range P,
        ∫ _x in ((j : ℝ) * step)..(((j + 1 : ℕ) : ℝ) * step), h ((j : ℝ) * step) := by
    unfold trapSumReal
    rw [Fin.sum_univ_eq_sum_range (fun j => h (2 * Real.pi * (j : ℝ) / (P : ℝ))) P]
    have hterm : ∀ j : ℕ,
        ∫ _x in ((j : ℝ) * step)..(((j + 1 : ℕ) : ℝ) * step), h ((j : ℝ) * step) =
        step * h (2 * Real.pi * (j : ℝ) / (P : ℝ)) := by
      intro j
      rw [intervalIntegral.integral_const, smul_eq_mul]
      have hlen : ((j + 1 : ℕ) : ℝ) * step - (j : ℝ) * step = step := by push_cast; ring
      have harg : (j : ℝ) * step = 2 * Real.pi * (j : ℝ) / (P : ℝ) := by
        dsimp only [step]; ring
      rw [hlen, harg]
    simp_rw [hterm, ← Finset.mul_sum]
    dsimp only [step]
    field_simp [two_pi_pos.ne', hP_pos.ne']
  unfold circleAvgReal
  rw [htrap_eq, hsplit, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_pos (inv_pos.mpr two_pi_pos)]
  have hsum_le :
      |∑ j ∈ Finset.range P,
        ((∫ _x in ((j : ℝ) * step)..(((j + 1 : ℕ) : ℝ) * step), h ((j : ℝ) * step)) -
         (∫ x in ((j : ℝ) * step)..(((j + 1 : ℕ) : ℝ) * step), h x))| ≤
      (P : ℝ) * (L * step ^ 2) := by
    calc
      _ ≤ ∑ j ∈ Finset.range P,
            |(∫ _x in ((j : ℝ) * step)..(((j + 1 : ℕ) : ℝ) * step), h ((j : ℝ) * step)) -
             (∫ x in ((j : ℝ) * step)..(((j + 1 : ℕ) : ℝ) * step), h x)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range P, L * step ^ 2 := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [← intervalIntegral.integral_sub intervalIntegrable_const
              (hcont.intervalIntegrable _ _)]
            have hle_end : (j : ℝ) * step ≤ ((j + 1 : ℕ) : ℝ) * step := by
              push_cast; linarith
            have hint_bound := intervalIntegral.norm_integral_le_of_norm_le_const
              (a := (j : ℝ) * step) (b := ((j + 1 : ℕ) : ℝ) * step) (C := L * step)
              (f := fun x => h ((j : ℝ) * step) - h x) fun x hx => by
                rw [Set.uIoc_of_le hle_end] at hx
                rw [Real.norm_eq_abs]
                refine (hlip _ _).trans (mul_le_mul_of_nonneg_left ?_ hL)
                have hdiff : |(j : ℝ) * step - x| ≤ step := by
                  rw [abs_le]
                  push_cast at hx
                  constructor <;> linarith [hx.1, hx.2]
                exact hdiff
            rw [Real.norm_eq_abs] at hint_bound
            have hlen : |((j + 1 : ℕ) : ℝ) * step - (j : ℝ) * step| = step := by
              have : ((j + 1 : ℕ) : ℝ) * step - (j : ℝ) * step = step := by push_cast; ring
              rw [this, abs_of_pos hstep_pos]
            rw [hlen] at hint_bound
            linarith [show L * step * step = L * step ^ 2 by ring]
      _ = (P : ℝ) * (L * step ^ 2) := by simp
  calc
    (2 * Real.pi)⁻¹ *
        |∑ j ∈ Finset.range P,
          ((∫ _x in ((j : ℝ) * step)..(((j + 1 : ℕ) : ℝ) * step), h ((j : ℝ) * step)) -
           (∫ x in ((j : ℝ) * step)..(((j + 1 : ℕ) : ℝ) * step), h x))|
        ≤ (2 * Real.pi)⁻¹ * ((P : ℝ) * (L * step ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr two_pi_pos.le)
    _ = 2 * Real.pi * L / (P : ℝ) := by
          dsimp only [step]
          field_simp [two_pi_pos.ne', hP_pos.ne']

end Papers.subset_sum_product_0488

