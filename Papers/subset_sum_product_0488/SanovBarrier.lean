module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.MeasureTheory.Integral.Prod
public import Papers.subset_sum_product_0488.BoxcarBase

/-!
# Explicit-Alias Sanov Information-Theoretic Barrier (`tau >= 0.4798`)

Formalizes the information-theoretic Sanov lower bound companion to M3's Boxcar-10 upper bound:
for ANY explicit-alias design constrained by `eta >= 1 - tau`, ALL `0 < tau <= 4798 / 10000`,
and ALL `c >= 0`:
1. `gibbs_variational_lower_bound`: exact Donsker-Varadhan / Gibbs variational lower bound on
   `[0, 2*pi]`;
2. `two_way_lsf_sanov_bound`: universal Sanov bound `E_p[u] <= KL(p)` for ANY continuous positive
   2-way LSF filtering triple `(f_*, g_*, K)` on the circle;
3. `sanov_p1_witness`: closed-form density `p_1(x) = 1 + cos x` certifying `0 <= c <= 1 / 2`;
4. `sanov_step_witness`: kernel-checked 160-bin graded step-function density (via
   `BoxcarScalars.sanov_witness_dyad_ok` + concavity trapezoid lower bound on `log_2(2 + 2 cos x)`)
   certifying `KL <= 404 / 10000` and `E[log_2 M^2] - KL > 5202 / 10000` for `c >= 1 / 2`;
5. `explicit_alias_sanov_barrier`: Headline Theorem 3 establishing BOTH the optimal-`u` Holder
   barrier AND the universal 2-way LSF barrier strictly exceeding `1 - tau`.
-/

@[expose] public section

namespace Papers.subset_sum_product_0488

open scoped BigOperators
open MeasureTheory

/-! ### Part 1: Circle KL Divergence, Gibbs Variational Bound & 2-Way LSF Sanov Inequality -/

/-- Helper: two functions agreeing on `Ioc a b` (with `a ≤ b`) share `IntervalIntegrable`. -/
private lemma intervalIntegrable_congr_Ioc {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (h : ∀ x ∈ Set.Ioc a b, f x = g x) :
    IntervalIntegrable g volume a b := by
  refine ⟨hf.1.congr_fun h measurableSet_Ioc, ?_⟩
  rw [Set.Ioc_eq_empty (not_lt.mpr hab)]
  exact integrableOn_empty

/-- Helper: two functions agreeing on `Ioo a b` (with `a ≤ b`) share `IntervalIntegrable`. -/
private lemma intervalIntegrable_congr_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (h : ∀ x ∈ Set.Ioo a b, f x = g x) :
    IntervalIntegrable g volume a b := by
  refine ⟨hf.1.congr ?_, ?_⟩
  · have hae : ∀ᵐ x ∂volume, x ≠ b := ae_iff.mpr (by simp)
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hae] with x hx hne
    exact h x ⟨hx.1, lt_of_le_of_ne hx.2 hne⟩
  · rw [Set.Ioc_eq_empty (not_lt.mpr hab)]
    exact integrableOn_empty

private theorem sanovLog2M2Fn_valid :
    ∀ k : Fin 161, (sanovLog2M2Fn k.1).lo ≤ (sanovLog2M2Fn k.1).hi := by
  decide +kernel

/-- Base-2 Kullback-Leibler divergence `KL(p || unif)` on `[0, 2*pi]` (with `0 * logb 2 0 = 0`). -/
noncomputable def circleKL (p : ℝ → ℝ) : ℝ :=
  circleAvgReal (fun x => p x * Real.logb 2 (p x))

/-- Valid normalized probability density on `[0, 2*pi]`. -/
def IsCircleDensity (p : ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi), 0 ≤ p x) ∧
  IntervalIntegrable p volume 0 (2 * Real.pi) ∧
  IntervalIntegrable (fun x => p x * Real.logb 2 (p x)) volume 0 (2 * Real.pi) ∧
  circleAvgReal p = 1

/-- Standard 2-way LSF filtering gain `u(x) = E_{w ~ K_x}[log_2(f_*(x+w) g_*(w) / K_x(w))]`. -/
noncomputable def twoWayLSFGain (fStar gStar : ℝ → ℝ) (K : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  circleAvgReal (fun w =>
    K x w * (Real.logb 2 (fStar (x + w)) + Real.logb 2 (gStar w) - Real.logb 2 (K x w)))

/-- **Donsker-Varadhan / Gibbs Variational Lower Bound on `[0, 2*pi]`:**
for any circle density `p` and nonnegative weight `W` that is strictly positive wherever `p > 0`,
`E_p[log_2 W] - KL(p) <= log_2(E_unif[W])`. -/
theorem gibbs_variational_lower_bound {p W : ℝ → ℝ}
    (hp : IsCircleDensity p)
    (hW_nn : ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi), 0 ≤ W x)
    (hW_pos : ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi), 0 < p x → 0 < W x)
    (hW_int : IntervalIntegrable W volume 0 (2 * Real.pi))
    (hpW_int : IntervalIntegrable (fun x => p x * Real.logb 2 (W x)) volume 0 (2 * Real.pi))
    (hZ_pos : 0 < circleAvgReal W) :
    circleAvgReal (fun x => p x * Real.logb 2 (W x)) - circleKL p ≤
      Real.logb 2 (circleAvgReal W) := by
  set Z := circleAvgReal W
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpt : ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      (p x * Real.logb 2 (W x) - p x * Real.logb 2 (p x) - p x * Real.logb 2 Z) * Real.log 2 ≤
        W x / Z - p x := by
    intro x hx
    have hp_nn : 0 ≤ p x := hp.1 x hx
    rcases eq_or_lt_of_le hp_nn with h0 | hpos
    · rw [← h0]; simp [div_nonneg (hW_nn x hx) hZ_pos.le]
    · have hWp : 0 < W x := hW_pos x hx hpos
      have hr_pos : 0 < W x / (Z * p x) := div_pos hWp (mul_pos hZ_pos hpos)
      have hlog := Real.log_le_sub_one_of_pos hr_pos
      have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
      have hlhs : p x * Real.log (W x / (Z * p x)) =
          (p x * Real.logb 2 (W x) - p x * Real.logb 2 (p x) - p x * Real.logb 2 Z) * Real.log 2 :=
            by
        rw [Real.log_div hWp.ne' (mul_pos hZ_pos hpos).ne', Real.log_mul hZ_pos.ne' hpos.ne']
        simp only [Real.logb]
        field_simp [hln2.ne']
        ring
      have hrhs : p x * (W x / (Z * p x) - 1) = W x / Z - p x := by
        field_simp [hZ_pos.ne', hpos.ne']
      linarith
  have hInt1 : IntervalIntegrable
      (fun x => (p x * Real.logb 2 (W x) - p x * Real.logb 2 (p x) - p x * Real.logb 2 Z) *
        Real.log 2)
      volume 0 (2 * Real.pi) :=
    ((hpW_int.sub hp.2.2.1).sub (hp.2.1.mul_const _)).mul_const _
  have hInt2 : IntervalIntegrable (fun x => W x / Z - p x) volume 0 (2 * Real.pi) :=
    (hW_int.div_const Z).sub hp.2.1
  have hle := intervalIntegral.integral_mono_on two_pi_pos.le hInt1 hInt2 hpt
  have hle' := mul_le_mul_of_nonneg_left hle (inv_pos.mpr two_pi_pos).le
  have hL : (2 * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi),
      (p x * Real.logb 2 (W x) - p x * Real.logb 2 (p x) - p x * Real.logb 2 Z) * Real.log 2 =
      (circleAvgReal (fun x => p x * Real.logb 2 (W x)) - circleKL p - Real.logb 2 Z) *
        Real.log 2 := by
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub (hpW_int.sub hp.2.2.1) (hp.2.1.mul_const _),
      intervalIntegral.integral_sub hpW_int hp.2.2.1,
      intervalIntegral.integral_mul_const]
    have hp1 : (2 * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi), p x = 1 := hp.2.2.2
    unfold circleKL circleAvgReal
    calc
      (2 * Real.pi)⁻¹ * ((((∫ x in (0 : ℝ)..(2 * Real.pi), p x * Real.logb 2 (W x)) -
            ∫ x in (0 : ℝ)..(2 * Real.pi), p x * Real.logb 2 (p x)) -
            (∫ x in (0 : ℝ)..(2 * Real.pi), p x) * Real.logb 2 Z) * Real.log 2)
          = ((2 * Real.pi)⁻¹ * (∫ x in (0 : ℝ)..(2 * Real.pi), p x * Real.logb 2 (W x)) -
            (2 * Real.pi)⁻¹ * (∫ x in (0 : ℝ)..(2 * Real.pi), p x * Real.logb 2 (p x)) -
            ((2 * Real.pi)⁻¹ * (∫ x in (0 : ℝ)..(2 * Real.pi),
              p x)) * Real.logb 2 Z) * Real.log 2 := by ring
      _ = ((2 * Real.pi)⁻¹ * (∫ x in (0 : ℝ)..(2 * Real.pi), p x * Real.logb 2 (W x)) -
            (2 * Real.pi)⁻¹ * (∫ x in (0 : ℝ)..(2 * Real.pi), p x * Real.logb 2 (p x)) -
            Real.logb 2 Z) * Real.log 2 := by rw [hp1, one_mul]
  have hR : (2 * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi), (W x / Z - p x) = 0 := by
    rw [intervalIntegral.integral_sub (hW_int.div_const Z) hp.2.1, intervalIntegral.integral_div]
    have hp1 : (2 * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi), p x = 1 := hp.2.2.2
    have hZ : (2 * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi), W x = Z := rfl
    calc
      (2 * Real.pi)⁻¹ * ((∫ x in (0 : ℝ)..(2 * Real.pi), W x) / Z -
            ∫ x in (0 : ℝ)..(2 * Real.pi), p x)
          = ((2 * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi), W x) / Z -
            (2 * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi), p x := by ring
      _ = Z / Z - 1 := by rw [hZ, hp1]
      _ = 0 := by rw [div_self hZ_pos.ne', sub_self]
  rw [hL, hR] at hle'
  have hdiv := nonpos_of_mul_nonpos_left hle' hln2
  linarith

/-- Helper: double circle average of `(x, w) ↦ fStar (x + w) * gStar w` equals `1`. -/
lemma circleAvgReal_conv_eq_one {fStar gStar : ℝ → ℝ}
    (hf_cont : Continuous fStar) (hg_cont : Continuous gStar)
    (hf_per : Function.Periodic fStar (2 * Real.pi))
    (hf_avg : circleAvgReal fStar = 1) (hg_avg : circleAvgReal gStar = 1) :
    circleAvgReal (fun x => circleAvgReal (fun w => fStar (x + w) * gStar w)) = 1 := by
  have hcont2 : Continuous (fun q : ℝ × ℝ => fStar (q.1 + q.2) * gStar q.2) :=
    (hf_cont.comp (continuous_fst.add continuous_snd)).mul (hg_cont.comp continuous_snd)
  set μ := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
  have hbox : Integrable (Function.uncurry fun x w => fStar (x + w) * gStar w) (μ.prod μ) := by
    have hcomp : IsCompact (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
      isCompact_Icc.prod isCompact_Icc
    have hint : IntegrableOn (Function.uncurry fun x w => fStar (x + w) * gStar w)
        (Set.Ioc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioc (0 : ℝ) (2 * Real.pi)) (volume.prod volume) :=
      (hcont2.continuousOn.integrableOn_compact hcomp).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    unfold IntegrableOn at hint
    rwa [← Measure.prod_restrict] at hint
  have hswap : ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ w in
    (0 : ℝ)..(2 * Real.pi), fStar (x + w) * gStar w =
      ∫ w in (0 : ℝ)..(2 * Real.pi), ∫ x in (0 : ℝ)..(2 * Real.pi), fStar (x + w) * gStar w := by
    simp_rw [intervalIntegral.integral_of_le two_pi_pos.le]
    exact MeasureTheory.integral_integral_swap hbox
  unfold circleAvgReal
  rw [intervalIntegral.integral_const_mul, hswap]
  have hinner : ∀ w : ℝ, ∫ x in (0 : ℝ)..(2 * Real.pi), fStar (x + w) * gStar w =
      (2 * Real.pi) * gStar w := fun w => by
    rw [intervalIntegral.integral_mul_const]
    have hshift : ∫ x in (0 : ℝ)..(2 * Real.pi), fStar (x + w) =
        ∫ x in (0 : ℝ)..(2 * Real.pi), fStar x := by
      have h1 := intervalIntegral.integral_comp_add_right fStar w (a := (0 : ℝ)) (b := 2 * Real.pi)
      rw [zero_add, add_comm (2 * Real.pi) w] at h1
      have h2 := hf_per.intervalIntegral_add_eq w 0
      simpa using h1.trans h2
    rw [hshift]
    have hf1 : ∫ x in (0 : ℝ)..(2 * Real.pi), fStar x = 2 * Real.pi := by
      unfold circleAvgReal at hf_avg
      have := congrArg ((2 * Real.pi) * ·) hf_avg
      simpa [← mul_assoc, mul_inv_cancel₀ two_pi_pos.ne'] using this
    rw [hf1]
  simp_rw [hinner]
  rw [intervalIntegral.integral_const_mul]
  have hg1 : ∫ w in (0 : ℝ)..(2 * Real.pi), gStar w = 2 * Real.pi := by
    unfold circleAvgReal at hg_avg
    have := congrArg ((2 * Real.pi) * ·) hg_avg
    simpa [← mul_assoc, mul_inv_cancel₀ two_pi_pos.ne'] using this
  rw [hg1]
  field_simp [two_pi_pos.ne']

/-- **Universal 2-Way LSF Sanov Inequality:**
for ANY continuous positive `2*pi`-periodic densities `f_*, g_*` averaging to `1`, ANY continuous
positive kernel `K(x, w)` with `circleAvgReal (K x) = 1`, and ANY circle density `p` such that
`p * u` is integrable, the expected filtering gain satisfies `E_p[u] <= KL(p)`. -/
theorem two_way_lsf_sanov_bound {fStar gStar : ℝ → ℝ} {K : ℝ → ℝ → ℝ} {p : ℝ → ℝ}
    (hf_cont : Continuous fStar) (hg_cont : Continuous gStar)
    (hf_per : Function.Periodic fStar (2 * Real.pi))
    (hf_pos : ∀ x, 0 < fStar x) (hg_pos : ∀ w, 0 < gStar w)
    (hf_avg : circleAvgReal fStar = 1) (hg_avg : circleAvgReal gStar = 1)
    (hK_cont : ∀ x, Continuous (K x))
    (hK_pos : ∀ x w, 0 < K x w) (hK_avg : ∀ x, circleAvgReal (K x) = 1)
    (hp : IsCircleDensity p)
    (hpu_int : IntervalIntegrable (fun x => p x * twoWayLSFGain
      fStar gStar K x) volume 0 (2 * Real.pi)) :
    circleAvgReal (fun x => p x * twoWayLSFGain fStar gStar K x) ≤ circleKL p := by
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set Qs : ℝ → ℝ := fun x => circleAvgReal (fun w => fStar (x + w) * gStar w)
  have hQs_cont : Continuous Qs := by
    unfold Qs circleAvgReal
    have hcont2 : Continuous (fun q : ℝ × ℝ => fStar (q.1 + q.2) * gStar q.2) :=
      (hf_cont.comp (continuous_fst.add continuous_snd)).mul (hg_cont.comp continuous_snd)
    exact continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hcont2 0 (2 * Real.pi))
  have hpt_x : ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      (p x * twoWayLSFGain fStar gStar K x - p x * Real.logb 2 (p x)) * Real.log 2 ≤
        Qs x - p x := by
    intro x hx
    have hp_nn : 0 ≤ p x := hp.1 x hx
    rcases eq_or_lt_of_le hp_nn with h0 | hpos
    · rw [← h0]; simp only [zero_mul, sub_zero]
      unfold Qs circleAvgReal
      exact mul_nonneg (inv_nonneg.mpr two_pi_pos.le)
        (intervalIntegral.integral_nonneg two_pi_pos.le fun w _ =>
          mul_nonneg (hf_pos _).le (hg_pos _).le)
    · have hpt_w : ∀ w ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
          (p x * K x w * (Real.logb 2 (fStar (x + w)) + Real.logb 2 (gStar w) -
            Real.logb 2 (K x w) - Real.logb 2 (p x))) * Real.log 2 ≤
            fStar (x + w) * gStar w - p x * K x w := fun w _ => by
        have hKp : 0 < K x w := hK_pos x w
        have hr_pos : 0 < (fStar (x + w) * gStar w) / (p x * K x w) :=
          div_pos (mul_pos (hf_pos _) (hg_pos _)) (mul_pos hpos hKp)
        have hlog := Real.log_le_sub_one_of_pos hr_pos
        have hmul := mul_le_mul_of_nonneg_left hlog (mul_pos hpos hKp).le
        have hlhs : p x * K x w * Real.log ((fStar (x + w) * gStar w) / (p x * K x w)) =
            (p x * K x w * (Real.logb 2 (fStar (x + w)) + Real.logb 2 (gStar w) -
              Real.logb 2 (K x w) - Real.logb 2 (p x))) * Real.log 2 := by
          rw [Real.log_div (mul_pos (hf_pos _) (hg_pos _)).ne' (mul_pos hpos hKp).ne',
            Real.log_mul (hf_pos _).ne' (hg_pos _).ne', Real.log_mul hpos.ne' hKp.ne']
          simp only [Real.logb]
          field_simp [hln2.ne']
          ring
        have hrhs : p x * K x w * ((fStar (x + w) * gStar w) / (p x * K x w) - 1) =
            fStar (x + w) * gStar w - p x * K x w := by
          field_simp [hpos.ne', hKp.ne']
        linarith
      have hcw1 : Continuous (fun w => K x w *
          (Real.logb 2 (fStar (x + w)) + Real.logb 2 (gStar w) - Real.logb 2 (K x w))) :=
        (hK_cont x).mul
          ((((hf_cont.comp (continuous_const.add continuous_id)).log fun w =>
            (hf_pos _).ne').div_const _ |>.add
            ((hg_cont.log fun w => (hg_pos _).ne').div_const _)).sub
            (((hK_cont x).log fun w => (hK_pos x w).ne').div_const _))
      have hcw_lhs : Continuous (fun w =>
          (p x * K x w * (Real.logb 2 (fStar (x + w)) + Real.logb 2 (gStar w) -
            Real.logb 2 (K x w) - Real.logb 2 (p x))) * Real.log 2) := by
        have heq : (fun w => (p x * K x w * (Real.logb 2 (fStar (x + w)) + Real.logb 2 (gStar w) -
              Real.logb 2 (K x w) - Real.logb 2 (p x))) * Real.log 2) =
            fun w => ((p x * Real.log 2) * (K x w * (Real.logb 2 (fStar (x + w)) +
              Real.logb 2 (gStar w) - Real.logb 2 (K x w))) -
              (p x * Real.logb 2 (p x) * Real.log 2) * K x w) := by
          funext w; ring
        rw [heq]; exact (hcw1.const_mul _).sub ((hK_cont x).const_mul _)
      have hcw_rhs : Continuous (fun w => fStar (x + w) * gStar w - p x * K x w) :=
        ((hf_cont.comp (continuous_const.add continuous_id)).mul hg_cont).sub
          ((hK_cont x).const_mul _)
      have hint := intervalIntegral.integral_mono_on (μ := volume) two_pi_pos.le
        (hcw_lhs.intervalIntegrable _ _) (hcw_rhs.intervalIntegrable _ _) hpt_w
      have hint' := mul_le_mul_of_nonneg_left hint (inv_pos.mpr two_pi_pos).le
      have hLw : (2 * Real.pi)⁻¹ * ∫ w in (0 : ℝ)..(2 * Real.pi),
          (p x * K x w * (Real.logb 2 (fStar (x + w)) + Real.logb 2 (gStar w) -
            Real.logb 2 (K x w) - Real.logb 2 (p x))) * Real.log 2 =
          (p x * twoWayLSFGain fStar gStar K x - p x * Real.logb 2 (p x)) * Real.log 2 := by
        have heq : (fun w => (p x * K x w * (Real.logb 2 (fStar (x + w)) + Real.logb 2 (gStar w) -
              Real.logb 2 (K x w) - Real.logb 2 (p x))) * Real.log 2) =
            fun w => ((p x * Real.log 2) * (K x w * (Real.logb 2 (fStar (x + w)) +
              Real.logb 2 (gStar w) - Real.logb 2 (K x w))) -
              (p x * Real.logb 2 (p x) * Real.log 2) * K x w) := by
          funext w; ring
        rw [heq, intervalIntegral.integral_sub ((hcw1.const_mul _).intervalIntegrable _ _)
          (((hK_cont x).const_mul _).intervalIntegrable _ _)]
        rw [intervalIntegral.integral_const_mul (μ := volume),
          intervalIntegral.integral_const_mul (μ := volume)]
        have hK1 : (2 * Real.pi)⁻¹ * ∫ w in (0 : ℝ)..(2 * Real.pi), K x w = 1 := hK_avg x
        unfold twoWayLSFGain circleAvgReal
        calc
          (2 * Real.pi)⁻¹ * ((p x * Real.log 2) * (∫ w in (0 : ℝ)..(2 * Real.pi), K x w *
                (Real.logb 2 (fStar (x + w)) + Real.logb 2 (gStar w) - Real.logb 2 (K x w))) -
              (p x * Real.logb 2 (p x) * Real.log 2) * ∫ w in (0 : ℝ)..(2 * Real.pi), K x w)
              = (p x * ((2 * Real.pi)⁻¹ * ∫ w in (0 : ℝ)..(2 * Real.pi), K x w *
                  (Real.logb 2 (fStar (x + w)) + Real.logb 2 (gStar w) - Real.logb 2 (K x w))) -
                (p x * Real.logb 2 (p x)) * ((2 * Real.pi)⁻¹ * ∫ w in
                  (0 : ℝ)..(2 * Real.pi), K x w)) *
                Real.log 2 := by ring
          _ = (p x * ((2 * Real.pi)⁻¹ * ∫ w in (0 : ℝ)..(2 * Real.pi), K x w *
                  (Real.logb 2 (fStar (x + w)) + Real.logb 2 (gStar w) - Real.logb 2 (K x w))) -
                p x * Real.logb 2 (p x)) * Real.log 2 := by rw [hK1, mul_one]
      have hRw : (2 * Real.pi)⁻¹ * ∫ w in (0 : ℝ)..(2 * Real.pi),
          (fStar (x + w) * gStar w - p x * K x w) = Qs x - p x := by
        have hcfg : Continuous (fun w => fStar (x + w) * gStar w) :=
          (hf_cont.comp (continuous_const.add continuous_id)).mul hg_cont
        have hcK : Continuous (fun w => p x * K x w) := (hK_cont x).const_mul _
        rw [intervalIntegral.integral_sub (hcfg.intervalIntegrable _ _)
          (hcK.intervalIntegrable _ _),
          intervalIntegral.integral_const_mul]
        have hK1 : (2 * Real.pi)⁻¹ * ∫ w in (0 : ℝ)..(2 * Real.pi), K x w = 1 := hK_avg x
        unfold Qs circleAvgReal
        calc
          (2 * Real.pi)⁻¹ * ((∫ w in (0 : ℝ)..(2 * Real.pi), fStar (x + w) * gStar w) -
              p x * ∫ w in (0 : ℝ)..(2 * Real.pi), K x w)
              = (2 * Real.pi)⁻¹ * (∫ w in (0 : ℝ)..(2 * Real.pi), fStar (x + w) * gStar w) -
                p x * ((2 * Real.pi)⁻¹ * ∫ w in (0 : ℝ)..(2 * Real.pi), K x w) := by ring
          _ = (2 * Real.pi)⁻¹ * (∫ w in (0 : ℝ)..(2 * Real.pi), fStar (x + w) * gStar w) - p x := by
                rw [hK1, mul_one]
      rwa [hLw, hRw] at hint'
  have hIntL : IntervalIntegrable
      (fun x => (p x * twoWayLSFGain fStar gStar K x - p x * Real.logb 2 (p x)) * Real.log 2)
      volume 0 (2 * Real.pi) := (hpu_int.sub hp.2.2.1).mul_const _
  have hIntR : IntervalIntegrable (fun x => Qs x - p x) volume 0 (2 * Real.pi) :=
    (hQs_cont.intervalIntegrable _ _).sub hp.2.1
  have hle := mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_on two_pi_pos.le hIntL hIntR hpt_x)
    (inv_pos.mpr two_pi_pos).le
  have hL : (2 * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi),
      (p x * twoWayLSFGain fStar gStar K x - p x * Real.logb 2 (p x)) * Real.log 2 =
      (circleAvgReal (fun x => p x * twoWayLSFGain fStar gStar K x) - circleKL p) * Real.log 2 := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub hpu_int hp.2.2.1]
    unfold circleKL circleAvgReal; ring
  have hR : (2 * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi), (Qs x - p x) = 0 := by
    rw [intervalIntegral.integral_sub (hQs_cont.intervalIntegrable _ _) hp.2.1]
    have hQs1 : (2 * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi), Qs x = 1 :=
      circleAvgReal_conv_eq_one hf_cont hg_cont hf_per hf_avg hg_avg
    have hp1 : (2 * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi), p x = 1 := hp.2.2.2
    calc
      (2 * Real.pi)⁻¹ * ((∫ x in (0 : ℝ)..(2 * Real.pi), Qs x) - ∫ x in (0 : ℝ)..(2 * Real.pi), p x)
          = (2 * Real.pi)⁻¹ * (∫ x in (0 : ℝ)..(2 * Real.pi), Qs x) -
            (2 * Real.pi)⁻¹ * (∫ x in (0 : ℝ)..(2 * Real.pi), p x) := by ring
      _ = 1 - 1 := by rw [hQs1, hp1]
      _ = 0 := sub_self 1
  rw [hL, hR] at hle
  linarith [nonpos_of_mul_nonpos_left hle hln2]

/-! ### Part 2: Closed-Form Witness `p_1(x) = 1 + cos x` (`0 <= c <= 1 / 2`) -/

/-- Closed-form cosine density `p_1(x) = 1 + cos x = M^2(x) / 2`. -/
noncomputable def sanovP1 (x : ℝ) : ℝ := 1 + Real.cos x

lemma sanovP1_isCircleDensity : IsCircleDensity sanovP1 := by
  refine ⟨fun x _ => by unfold sanovP1; linarith [Real.neg_one_le_cos x],
    (continuous_const.add Real.continuous_cos).intervalIntegrable _ _, ?_, ?_⟩
  · have hcont : Continuous (fun x => sanovP1 x * Real.logb 2 (sanovP1 x)) := by
      have heq : (fun x => sanovP1 x * Real.logb 2 (sanovP1 x)) =
          fun x => (sanovP1 x * Real.log (sanovP1 x)) / Real.log 2 := funext fun x => by
        rw [Real.logb]; ring
      rw [heq]
      exact (Real.continuous_mul_log.comp (continuous_const.add Real.continuous_cos)).div_const _
    exact hcont.intervalIntegrable _ _
  · unfold circleAvgReal sanovP1
    rw [intervalIntegral.integral_add intervalIntegrable_const
      (Real.continuous_cos.intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul, integral_cos, Real.sin_two_pi, Real.sin_zero,
      sub_self, add_zero, sub_zero, mul_one, inv_mul_cancel₀ two_pi_pos.ne']

lemma sanovP1_witness_bounds :
    IntervalIntegrable (fun x => sanovP1 x * Real.logb 2 (boxcarM2 x)) volume 0 (2 * Real.pi) ∧
    circleAvgReal (fun x => sanovP1 x * Real.logb 2 (boxcarM2 x)) - circleKL sanovP1 = 1 ∧
    circleKL sanovP1 < 3 / 4 := by
  have hpt_id : ∀ x : ℝ, sanovP1 x * Real.logb 2 (boxcarM2 x) =
      sanovP1 x + sanovP1 x * Real.logb 2 (sanovP1 x) := fun x => by
    have hnn : 0 ≤ sanovP1 x := by unfold sanovP1; linarith [Real.neg_one_le_cos x]
    rcases eq_or_lt_of_le hnn with h0 | hpos
    · rw [← h0]; simp
    · have hm2 : boxcarM2 x = 2 * sanovP1 x := by unfold boxcarM2 sanovP1; ring
      rw [hm2, Real.logb_mul (by norm_num) hpos.ne', Real.logb_self_eq_one (by norm_num)]
      ring
  have hp1 := sanovP1_isCircleDensity
  have hIntM2 : IntervalIntegrable (fun x => sanovP1 x * Real.logb 2 (boxcarM2 x)) volume 0 (2 *
    Real.pi) := by
    simp_rw [hpt_id]; exact hp1.2.1.add hp1.2.2.1
  have hdiff : circleAvgReal (fun x => sanovP1 x * Real.logb 2 (boxcarM2 x)) - circleKL sanovP1 =
    1 := by
    unfold circleKL circleAvgReal
    simp_rw [hpt_id]
    rw [intervalIntegral.integral_add hp1.2.1 hp1.2.2.1]
    have h1 : (2 * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi), sanovP1 x = 1 := hp1.2.2.2
    linarith
  have hkl : circleKL sanovP1 < 3 / 4 := by
    have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hpt : ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        sanovP1 x * Real.logb 2 (sanovP1 x) ≤ (Real.cos x + (Real.cos x) ^ 2) / Real.log 2 :=
          fun x _ => by
      rw [Real.logb, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ hln2.le
      have hnn : 0 ≤ sanovP1 x := by unfold sanovP1; linarith [Real.neg_one_le_cos x]
      rcases eq_or_lt_of_le hnn with h0 | hpos
      · have hcos : Real.cos x = -1 := by unfold sanovP1 at h0; linarith
        rw [← h0, zero_mul, hcos]; norm_num
      · have hlog := Real.log_le_sub_one_of_pos hpos
        have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
        have hid : sanovP1 x * (sanovP1 x - 1) = Real.cos x + (Real.cos x) ^ 2 := by
          unfold sanovP1; ring
        linarith
    have hIntR : IntervalIntegrable (fun x => (Real.cos x + (Real.cos x) ^ 2) / Real.log 2)
        volume 0 (2 * Real.pi) :=
      ((Real.continuous_cos.add (Real.continuous_cos.pow 2)).div_const _).intervalIntegrable _ _
    have hint := mul_le_mul_of_nonneg_left
      (intervalIntegral.integral_mono_on two_pi_pos.le hp1.2.2.1 hIntR hpt)
      (inv_pos.mpr two_pi_pos).le
    have hR : (2 * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi),
        (Real.cos x + (Real.cos x) ^ 2) / Real.log 2 = (1 / 2) / Real.log 2 := by
      have hcos2 : ∀ x : ℝ, Real.cos x + (Real.cos x) ^ 2 =
        Real.cos x + (1 + Real.cos (2 * x)) / 2 := fun x => by
        have := Real.cos_two_mul x; linarith
      rw [intervalIntegral.integral_div]
      simp_rw [hcos2]
      have h1 : ∫ x in (0 : ℝ)..(2 * Real.pi), (Real.cos x + (1 + Real.cos (2 * x)) / 2) =
        Real.pi := by
        have hc2 : Continuous (fun x : ℝ => Real.cos (2 * x)) :=
          Real.continuous_cos.comp (continuous_const.mul continuous_id)
        have hcr : Continuous (fun x : ℝ => (1 + Real.cos (2 * x)) / 2) :=
          (continuous_const.add hc2).div_const 2
        rw [intervalIntegral.integral_add (Real.continuous_cos.intervalIntegrable _ _)
          (hcr.intervalIntegrable _ _),
          integral_cos, Real.sin_two_pi, Real.sin_zero, sub_self, zero_add,
          intervalIntegral.integral_div,
          intervalIntegral.integral_add intervalIntegrable_const (hc2.intervalIntegrable _ _),
          intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
        have hcos2x : ∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * x) = 0 := by
          have hcomp := intervalIntegral.integral_comp_mul_left (f := Real.cos) (a := (0 : ℝ))
            (b := 2 * Real.pi) (c := (2 : ℝ)) (by norm_num)
          rw [mul_zero, integral_cos] at hcomp
          have hsin4 : Real.sin (2 * (2 * Real.pi)) = 0 := by
            have := Real.sin_add_int_mul_two_pi 0 2
            simpa using this
          rw [hsin4, Real.sin_zero, sub_self, smul_zero] at hcomp
          exact hcomp
        rw [hcos2x, add_zero]; ring
      rw [h1]; field_simp [two_pi_pos.ne', hln2.ne']
    have hkl_le : circleKL sanovP1 ≤ (1 / 2) / Real.log 2 := by
      unfold circleKL circleAvgReal; linarith
    have hln2_gt : (2 / 3 : ℝ) < Real.log 2 := by
      have hm := dLn2_mem.1
      have hnum : (2 / 3 : ℝ) < (dLn2.lo : ℝ) / (DSCALE : ℝ) := by
        unfold dLn2 DSCALE; norm_num
      exact hnum.trans_le hm
    have hdiv_lt : (1 / 2 : ℝ) / Real.log 2 < 3 / 4 := by
      rw [div_lt_iff₀ hln2]; linarith
    exact hkl_le.trans_lt hdiv_lt
  exact ⟨hIntM2, hdiff, hkl⟩

/-! ### Part 3: Concavity Trapezoid Bound & 160-Bin Step Witness (`c >= 1 / 2`) -/

/-- Concavity of `x ↦ log_2(2 + 2 cos x)` on `[0, pi)` via antitone derivative `-tan(x/2)/log 2`. -/
lemma concaveOn_logb_boxcarM2 :
    ConcaveOn ℝ (Set.Ico (0 : ℝ) Real.pi) (fun x => Real.logb 2 (boxcarM2 x)) := by
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcos_pos : ∀ x ∈ Set.Ico (0 : ℝ) Real.pi, 0 < Real.cos (x / 2) := fun x hx =>
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2]⟩
  have hM2_eq : ∀ x : ℝ, boxcarM2 x = 4 * (Real.cos (x / 2)) ^ 2 := fun x => by
    unfold boxcarM2
    have := Real.cos_two_mul (x / 2)
    rw [show 2 * (x / 2) = x by ring] at this
    linarith
  have hderiv : ∀ x ∈ Set.Ico (0 : ℝ) Real.pi,
      HasDerivAt (fun t => Real.logb 2 (boxcarM2 t)) (-(Real.tan (x / 2)) / Real.log 2) x := by
    intro x hx
    have hM2_pos : 0 < boxcarM2 x := by rw [hM2_eq]; positivity [hcos_pos x hx]
    have hd1 : HasDerivAt boxcarM2 (-2 * Real.sin x) x := by
      unfold boxcarM2
      have := (hasDerivAt_const x (2 : ℝ)).add ((Real.hasDerivAt_cos x).const_mul 2)
      convert this using 1; ring
    have hd2 : HasDerivAt (fun t => Real.logb 2 (boxcarM2 t)) ((-2 * Real.sin
      x) / boxcarM2 x / Real.log 2) x := by
      have := (hd1.log hM2_pos.ne').div_const (Real.log 2)
      simpa [Real.logb] using this
    convert hd2 using 1
    have hsin : Real.sin x = 2 * Real.sin (x / 2) * Real.cos (x / 2) := by
      have := Real.sin_two_mul (x / 2)
      rwa [show 2 * (x / 2) = x by ring] at this
    rw [hM2_eq x, hsin, Real.tan_eq_sin_div_cos]
    have hcne : Real.cos (x / 2) ≠ 0 := (hcos_pos x hx).ne'
    field_simp [hcne, hln2.ne']; ring
  have hanti : AntitoneOn (fun x => -(Real.tan (x / 2)) / Real.log 2) (Set.Ico (0 : ℝ) Real.pi) :=
    by
    intro x hx y hy hxy
    refine div_le_div_of_nonneg_right (neg_le_neg ?_) hln2.le
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    · exact (Real.strictMonoOn_tan
        ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2]⟩
        ⟨by linarith [hy.1, Real.pi_pos], by linarith [hy.2]⟩ (by linarith)).le
  refine AntitoneOn.concaveOn_of_deriv (convex_Ico 0 Real.pi) ?_ ?_ ?_
  · intro x hx
    exact (hderiv x hx).continuousAt.continuousWithinAt
  · intro x hx
    exact (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    rw [(hderiv x (interior_subset hx)).deriv, (hderiv y (interior_subset hy)).deriv]
    exact hanti (interior_subset hx) (interior_subset hy) hxy

/-- Hermite-Hadamard trapezoid lower bound for concave `log_2(2 + 2 cos x)` on `[a, b] ⊂ [0, pi)`.
-/
lemma integral_logb_boxcarM2_ge_trap {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b < Real.pi) :
    (b - a) * ((Real.logb 2 (boxcarM2 a) + Real.logb 2 (boxcarM2 b)) / 2) ≤
      ∫ x in a..b, Real.logb 2 (boxcarM2 x) := by
  have hconc := concaveOn_logb_boxcarM2
  have hM2_pos : ∀ x ∈ Set.Icc a b, 0 < boxcarM2 x := fun x hx => by
    have hcos : 0 < Real.cos (x / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2]⟩
    have hM2_eq : boxcarM2 x = 4 * (Real.cos (x / 2)) ^ 2 := by
      unfold boxcarM2
      have := Real.cos_two_mul (x / 2)
      rw [show 2 * (x / 2) = x by ring] at this
      linarith
    rw [hM2_eq]; positivity
  have hcont_g : ContinuousOn (fun x => Real.logb 2 (boxcarM2 x)) (Set.Icc a b) := by
    have hcontM : Continuous boxcarM2 := continuous_const.add
      (continuous_const.mul Real.continuous_cos)
    exact ((hcontM.continuousOn.log fun x hx => (hM2_pos x hx).ne').div_const (Real.log 2))
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  -- Substitute `x = (b - a) * t + a`, `t ∈ [0, 1]`:
  have hsub : ∫ t in (0 : ℝ)..(1 : ℝ), Real.logb 2 (boxcarM2 ((b - a) * t + a)) =
      (b - a)⁻¹ * ∫ x in a..b, Real.logb 2 (boxcarM2 x) := by
    have h := intervalIntegral.integral_comp_mul_add (f := fun x => Real.logb 2 (boxcarM2 x))
      (a := (0 : ℝ)) (b := 1) (c := b - a) (d := a) hba_pos.ne'
    simpa [mul_zero, zero_add, mul_one, sub_add_cancel] using h
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - t) * Real.logb 2 (boxcarM2 a) + t * Real.logb 2 (boxcarM2 b) ≤
        Real.logb 2 (boxcarM2 ((b - a) * t + a)) := fun t ht => by
    have h1 := hconc.2 ⟨ha, hab.trans hb⟩ ⟨ha.trans hab.le, hb⟩
      (sub_nonneg.mpr ht.2) ht.1 (by ring)
    have harg : (1 - t) • a + t • b = (b - a) * t + a := by simp only [smul_eq_mul]; ring
    rw [harg] at h1
    simpa only [smul_eq_mul] using h1
  have hcont_l : Continuous (fun t : ℝ => (1 - t) * Real.logb 2 (boxcarM2 a) + t *
    Real.logb 2 (boxcarM2 b)) :=
    ((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)
  have hcont_r : ContinuousOn (fun t : ℝ => Real.logb 2 (boxcarM2 ((b - a) * t +
    a))) (Set.Icc 0 1) :=
    hcont_g.comp ((continuous_const.mul continuous_id).add continuous_const).continuousOn
      fun t ht => ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have hmono := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
    (hcont_l.intervalIntegrable _ _) (hcont_r.intervalIntegrable_of_Icc (by norm_num)) hpt
  have hlhs : ∫ t in (0 : ℝ)..(1 : ℝ), ((1 - t) * Real.logb 2 (boxcarM2 a) + t *
    Real.logb 2 (boxcarM2 b)) =
      (Real.logb 2 (boxcarM2 a) + Real.logb 2 (boxcarM2 b)) / 2 := by
    have hrew : (fun t : ℝ => (1 - t) * Real.logb 2 (boxcarM2 a) + t * Real.logb 2 (boxcarM2 b)) =
        fun t => Real.logb 2 (boxcarM2 a) + (Real.logb 2 (boxcarM2 b) - Real.logb 2 (boxcarM2 a)) *
          t := by
      funext t; ring
    have hcl : Continuous (fun t : ℝ => (Real.logb 2 (boxcarM2 b) - Real.logb 2 (boxcarM2 a)) *
      t) :=
      continuous_const.mul continuous_id
    rw [hrew, intervalIntegral.integral_add (intervalIntegrable_const (μ := volume))
      (hcl.intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
    norm_num; ring
  rw [hlhs, hsub] at hmono
  have hmul := mul_le_mul_of_nonneg_left hmono hba_pos.le
  rwa [← mul_assoc, mul_inv_cancel₀ hba_pos.ne', one_mul] at hmul

/-- Partition nodes `sanovNode j = (sanovQNum j / sanovDen) * pi` on `[0, pi)`. -/
noncomputable def sanovNode (j : ℕ) : ℝ :=
  ((sanovQNum j : ℝ) / (sanovDen : ℝ)) * Real.pi

/-- Constant density weight on bin `j` of the 160-bin Sanov step witness. -/
noncomputable def sanovWeight (j : ℕ) : ℝ :=
  ((sanovMass j * sanovDen : ℕ) : ℝ) / ((sanovMtot * (sanovQNum (j + 1) - sanovQNum j) : ℕ) : ℝ)

/-- Half-circle `[0, pi]` step function density for the 160-bin Sanov witness. -/
noncomputable def sanovHalf (x : ℝ) : ℝ :=
  ∑ j : Fin sanovBins,
    if sanovNode j.1 ≤ x ∧ x < sanovNode (j.1 + 1) then sanovWeight j.1 else 0

/-- Full `[0, 2*pi]` symmetric 160-bin Sanov step witness density. -/
noncomputable def sanovDensity (x : ℝ) : ℝ :=
  if x ≤ Real.pi then sanovHalf x else sanovHalf (2 * Real.pi - x)

/-- Soundness of `dSinPoly3` against `sinPoly 3 t <= Real.sin t` for `t >= 0`. -/
lemma dSinPoly3_mem_and_lo_le_sin {tI : Dyad} {t : ℝ} (ht : tI.Mem t) (ht0 : 0 ≤ t) :
    (dSinPoly3 tI).Mem (sinPoly 3 t) ∧ ((dSinPoly3 tI).lo : ℝ) / (DSCALE : ℝ) ≤ Real.sin t := by
  have hhorner : sinPoly 3 t =
      t * (1 - t * t * (1 - t * t * (1 - t * t / 42) / 20) / 6) := by
    unfold sinPoly
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num; ring
  have ht2 : (dMul tI tI).Mem (t * t) := dMul_mem ht ht
  have hs1 : (dSub dOne (dDivNat (dMul tI tI) 42)).Mem (1 - t * t / 42) :=
    dSub_mem dOne_mem (dDivNat_mem (n := 42) ht2 (by norm_num))
  have hs2 : (dSub dOne (dDivNat (dMul (dMul tI tI) (dSub dOne (dDivNat (dMul tI tI) 42))) 20)).Mem
      (1 - t * t * (1 - t * t / 42) / 20) :=
    dSub_mem dOne_mem (dDivNat_mem (n := 20) (dMul_mem ht2 hs1) (by norm_num))
  have hs3 : (dSub dOne (dDivNat (dMul (dMul tI tI)
      (dSub dOne (dDivNat (dMul (dMul tI tI) (dSub dOne (dDivNat (dMul tI tI) 42))) 20))) 6)).Mem
      (1 - t * t * (1 - t * t * (1 - t * t / 42) / 20) / 6) :=
    dSub_mem dOne_mem (dDivNat_mem (n := 6) (dMul_mem ht2 hs2) (by norm_num))
  have hmem : (dSinPoly3 tI).Mem (sinPoly 3 t) := by
    rw [hhorner]; exact dMul_mem ht hs3
  exact ⟨hmem, hmem.1.trans ((cos_sin_alternating_bounds 1).2.2.2 t ht0)⟩

/-- Lower-bound soundness of the 161 endpoint evaluations `sanovLog2M2Fn j` against `log_2(2 + 2
cos(sanovNode j))`. -/
lemma sanovLog2M2Fn_lo_le (j : Fin 161) :
    ((sanovLog2M2Fn j.1).lo : ℝ) / (DSCALE : ℝ) ≤ Real.logb 2 (boxcarM2 (sanovNode j.1)) := by
  have hpt := sanovPt_ok_all j
  have hM2_eq : boxcarM2 (sanovNode j.1) = 4 * (Real.cos (sanovNode j.1 / 2)) ^ 2 := by
    unfold boxcarM2
    have := Real.cos_two_mul (sanovNode j.1 / 2)
    rw [show 2 * (sanovNode j.1 / 2) = sanovNode j.1 by ring] at this
    linarith
  have hden_pos : (0 : ℝ) < (sanovDen : ℝ) := by norm_num
  have hq_lt : sanovQNum j.1 < sanovDen := hpt.2.1
  have hnode_lt : sanovNode j.1 < Real.pi := by
    unfold sanovNode
    have h1 : (sanovQNum j.1 : ℝ) / (sanovDen : ℝ) < 1 :=
      (div_lt_one hden_pos).mpr (by exact_mod_cast hq_lt)
    nlinarith [Real.pi_pos]
  have hnode_nn : 0 ≤ sanovNode j.1 := by unfold sanovNode; positivity
  have hcos_pos : 0 < Real.cos (sanovNode j.1 / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hlog_eq : Real.logb 2 (boxcarM2 (sanovNode j.1)) =
      2 + 2 * Real.logb 2 (Real.cos (sanovNode j.1 / 2)) := by
    rw [hM2_eq, Real.logb_mul (by norm_num) (pow_pos hcos_pos 2).ne',
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), Real.logb_pow]
    push_cast; ring
  rw [hpt.1, hlog_eq]
  unfold sanovLog2M2Comp
  by_cases h0 : sanovQNum j.1 = 0
  · have hbeq : (sanovQNum j.1 == 0) = true := beq_iff_eq.mpr h0
    simp only [hbeq, ↓reduceIte]
    have hsn : sanovNode j.1 = 0 := by unfold sanovNode; simp [h0]
    rw [hsn, zero_div, Real.cos_zero, Real.logb_one, mul_zero, add_zero]
    have h2 : (dOfInt 2).Mem (2 : ℝ) := by simpa using dOfInt_mem 2
    exact h2.1
  · have hbeq : (sanovQNum j.1 == 0) = false := beq_false_of_ne h0
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    have hcond := hpt.2.2
    by_cases hle : 2 * sanovQNum j.1 ≤ sanovDen
    · simp only [hle, ↓reduceIte] at hcond ⊢
      have hang_mem : (dDivNat (dMul (dOfRat (sanovQNum j.1 : ℤ) sanovDen) dPi) 2).Mem
          (sanovNode j.1 / 2) := by
        unfold sanovNode
        have h1 := dDivNat_mem (n := 2)
          (dMul_mem (dOfRat_mem (p := (sanovQNum j.1 : ℤ)) (q := sanovDen) (by decide)) dPi_mem)
          (by norm_num)
        convert h1 using 1
      have hcos_mem := dCosQuarter_mem hang_mem hcond.1 hcond.2.1
      have hlog_mem := dLog2_mem hcos_mem hcond.2.2
      have htot := dAdd_mem (by simpa using dOfInt_mem 2) (by simpa using dScaleInt_mem 2 hlog_mem)
      exact htot.1
    · simp only [hle, ↓reduceIte] at hcond ⊢
      set un := sanovDen - sanovQNum j.1
      set t : ℝ := ((un : ℝ) / (sanovDen : ℝ)) * Real.pi / 2
      have ht_nn : 0 ≤ t := by dsimp only [t]; positivity
      have hcos_sin : Real.cos (sanovNode j.1 / 2) = Real.sin t := by
        have harg : sanovNode j.1 / 2 = Real.pi / 2 - t := by
          dsimp only [t, un]; unfold sanovNode
          rw [Nat.cast_sub hq_lt.le]; field_simp [hden_pos.ne']; ring
        rw [harg, Real.cos_pi_div_two_sub]
      rw [hcos_sin]
      have ht_mem : (dDivNat (dMul (dOfRat (un : ℤ) sanovDen) dPi) 2).Mem t := by
        dsimp only [t]
        have h1 := dDivNat_mem (n := 2)
          (dMul_mem (dOfRat_mem (p := (un : ℤ)) (q := sanovDen) (by decide)) dPi_mem)
          (by norm_num)
        convert h1 using 1
      set sp := dSinPoly3 (dDivNat (dMul (dOfRat (un : ℤ) sanovDen) dPi) 2)
      have hcond' : 0 < sp.lo := by
        have hun : ((un : ℕ) : ℤ) = (sanovDen : ℤ) - (sanovQNum j.1 : ℤ) := by
          dsimp only [un]; exact Int.ofNat_sub hq_lt.le
        rw [show sp = dSinPoly3 (dDivNat (dMul (dOfRat ((sanovDen : ℤ) -
          (sanovQNum j.1 : ℤ)) sanovDen) dPi) 2) by
          dsimp only [sp]; rw [hun]]
        exact hcond
      obtain ⟨hsp_mem, hsp_le⟩ := dSinPoly3_mem_and_lo_le_sin ht_mem ht_nn
      have hsp_pos : 0 < (sp.lo : ℝ) / (DSCALE : ℝ) := div_pos (Int.cast_pos.mpr hcond') dscale_pos
      have hlog_mono : Real.logb 2 ((sp.lo : ℝ) / (DSCALE : ℝ)) ≤ Real.logb 2 (Real.sin t) := by
        rw [Real.logb, Real.logb]
        exact div_le_div_of_nonneg_right (Real.log_le_log hsp_pos hsp_le) (Real.log_pos (by
          norm_num)).le
      have hlog_sp : ((dLog2 sp).lo : ℝ) / (DSCALE : ℝ) ≤
        Real.logb 2 ((sp.lo : ℝ) / (DSCALE : ℝ)) :=
        (dLog2_mem ⟨le_rfl, hsp_mem.1.trans hsp_mem.2⟩ hcond').1
      have hlog_lo : ((dLog2 sp).lo : ℝ) / (DSCALE : ℝ) ≤ Real.logb 2 (Real.sin t) :=
        hlog_sp.trans hlog_mono
      have htot_lo : ((dAdd (dOfInt 2) (dScaleInt 2 (dLog2 sp))).lo : ℝ) / (DSCALE : ℝ) ≤
          2 + 2 * Real.logb 2 (Real.sin t) := by
        have htot_mem := dAdd_mem (by simpa using dOfInt_mem 2)
          (by simpa using dScaleInt_mem 2 (dLog2_mem ⟨le_rfl, hsp_mem.1.trans hsp_mem.2⟩ hcond'))
        exact htot_mem.1.trans (by linarith [hlog_mono])
      exact htot_lo

/-- Helper: `sanovQNum` is strictly increasing on `0..160`. -/
lemma sanovQNum_strictMono {i j : ℕ} (hi : i < j) (hj : j ≤ sanovBins) :
    sanovQNum i < sanovQNum j := by
  induction j with
  | zero => omega
  | succ k ih =>
    have hk : k < sanovBins := by omega
    have hstep : sanovQNum k < sanovQNum (k + 1) := (sanov_witness_dyad_ok.2.1 ⟨k, hk⟩).2.1
    by_cases hik : i = k
    · rwa [hik]
    · exact (ih (by omega) (by omega)).trans hstep

lemma sanovNode_strictMono {i j : ℕ} (hi : i < j) (hj : j ≤ sanovBins) :
    sanovNode i < sanovNode j := by
  unfold sanovNode
  exact mul_lt_mul_of_pos_right
    (div_lt_div_of_pos_right (Nat.cast_lt.mpr (sanovQNum_strictMono hi hj)) (by norm_num))
    Real.pi_pos

/-- Helper: integrating a piecewise function supported on disjoint bins `Ico (sanovNode j)
(sanovNode (j+1))`
over `[0, pi]` decomposes cleanly as the finite sum of bin integrals. -/
private lemma integral_sanovBins (φ : ℕ → ℝ → ℝ)
    (hφ_int : ∀ j : Fin sanovBins,
      IntervalIntegrable (φ j.1) volume (sanovNode j.1) (sanovNode (j.1 + 1))) :
    IntervalIntegrable
      (fun x => ∑ j : Fin sanovBins,
        if sanovNode j.1 ≤ x ∧ x < sanovNode (j.1 + 1) then φ j.1 x else 0)
      volume 0 Real.pi ∧
    ∫ x in (0 : ℝ)..Real.pi,
      (∑ j : Fin sanovBins,
        if sanovNode j.1 ≤ x ∧ x < sanovNode (j.1 + 1) then φ j.1 x else 0) =
      ∑ j : Fin sanovBins, ∫ x in (sanovNode j.1)..(sanovNode (j.1 + 1)), φ j.1 x := by
  have hterm : ∀ j : Fin sanovBins,
      IntervalIntegrable
        (fun x => if sanovNode j.1 ≤ x ∧ x < sanovNode (j.1 + 1) then φ j.1 x else 0)
        volume 0 Real.pi ∧
      ∫ x in (0 : ℝ)..Real.pi,
        (if sanovNode j.1 ≤ x ∧ x < sanovNode (j.1 + 1) then φ j.1 x else 0) =
        ∫ x in (sanovNode j.1)..(sanovNode (j.1 + 1)), φ j.1 x := by
    intro j
    have hSB : sanovBins = 160 := rfl
    set a := sanovNode j.1
    set b := sanovNode (j.1 + 1)
    have ha0 : 0 ≤ a := by dsimp only [a]; unfold sanovNode; positivity
    have hab : a < b := sanovNode_strictMono (Nat.lt_succ_self j.1) (by omega)
    have hbpi : b < Real.pi := by
      dsimp only [b]; unfold sanovNode
      have hq := (sanovPt_ok_all ⟨j.1 + 1, by omega⟩).2.1
      have h1 : (sanovQNum (j.1 + 1) : ℝ) / (sanovDen : ℝ) < 1 :=
        (div_lt_one (by norm_num)).mpr (by exact_mod_cast hq)
      simpa using mul_lt_mul_of_pos_right h1 Real.pi_pos
    set f : ℝ → ℝ := fun x => if a ≤ x ∧ x < b then φ j.1 x else 0
    have h0a : IntervalIntegrable f volume 0 a :=
      intervalIntegrable_congr_Ioo ha0 (intervalIntegrable_const (c := (0 : ℝ))) fun x hx => by
        dsimp only [f]; split_ifs with h
        · linarith [hx.2, h.1]
        · rfl
    have hab_int : IntervalIntegrable f volume a b :=
      intervalIntegrable_congr_Ioo hab.le (hφ_int j) fun x hx => by
        dsimp only [f]; split_ifs with h
        · rfl
        · exfalso; exact h ⟨hx.1.le, hx.2⟩
    have hbpi_int : IntervalIntegrable f volume b Real.pi :=
      intervalIntegrable_congr_Ioc hbpi.le (intervalIntegrable_const (c := (0 : ℝ))) fun x hx => by
        dsimp only [f]; split_ifs with h
        · linarith [hx.1, h.2]
        · rfl
    have htot_int : IntervalIntegrable f volume 0 Real.pi := (h0a.trans hab_int).trans hbpi_int
    refine ⟨htot_int, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals (h0a.trans hab_int) hbpi_int,
      ← intervalIntegral.integral_add_adjacent_intervals h0a hab_int]
    have hI0a : ∫ x in (0 : ℝ)..a, f x = 0 := by
      have hcon : ∫ x in (0 : ℝ)..a, f x = ∫ _ in (0 : ℝ)..a, (0 : ℝ) :=
        intervalIntegral.integral_congr_ae (by
          have hae : ∀ᵐ x ∂volume, x ≠ a := ae_iff.mpr (by simp)
          filter_upwards [hae] with x hxa hx
          rw [Set.uIoc_of_le ha0] at hx
          dsimp only [f]; split_ifs with h
          · exact absurd (le_antisymm hx.2 h.1) hxa
          · rfl)
      simp [hcon]
    have hIbpi : ∫ x in b..Real.pi, f x = 0 := by
      have hcon : ∫ x in b..Real.pi, f x = ∫ _ in b..Real.pi, (0 : ℝ) :=
        intervalIntegral.integral_congr_ae (by
          filter_upwards with x hx
          rw [Set.uIoc_of_le hbpi.le] at hx
          dsimp only [f]; split_ifs with h
          · linarith [hx.1, h.2]
          · rfl)
      simp [hcon]
    have hIab : ∫ x in a..b, f x = ∫ x in a..b, φ j.1 x :=
      intervalIntegral.integral_congr_ae (by
        have hae : ∀ᵐ x ∂volume, x ≠ b := ae_iff.mpr (by simp)
        filter_upwards [hae] with x hxb hx
        rw [Set.uIoc_of_le hab.le] at hx
        dsimp only [f]; split_ifs with h
        · rfl
        · exfalso; exact h ⟨hx.1.le, lt_of_le_of_ne hx.2 hxb⟩)
    rw [hI0a, hIab, hIbpi, zero_add, add_zero]
  have hsum : ∀ s : Finset (Fin sanovBins),
      IntervalIntegrable (fun x => ∑ j ∈ s,
        if sanovNode j.1 ≤ x ∧ x < sanovNode (j.1 + 1) then φ j.1 x else 0) volume 0 Real.pi ∧
      ∫ x in (0 : ℝ)..Real.pi, (∑ j ∈ s,
        if sanovNode j.1 ≤ x ∧ x < sanovNode (j.1 + 1) then φ j.1 x else 0) =
      ∑ j ∈ s, ∫ x in sanovNode j.1..sanovNode (j.1 + 1), φ j.1 x := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · refine ⟨by simp [intervalIntegrable_const], ?_⟩
      simp
    · intro a s has ih
      have heq : (fun x => ∑ j ∈ insert a s,
            if sanovNode j.1 ≤ x ∧ x < sanovNode (j.1 + 1) then φ j.1 x else 0) =
          fun x => (if sanovNode a.1 ≤ x ∧ x < sanovNode (a.1 + 1) then φ a.1 x else 0) +
            ∑ j ∈ s, if sanovNode j.1 ≤ x ∧ x < sanovNode (j.1 + 1) then φ j.1 x else 0 := by
        funext x; exact Finset.sum_insert has
      rw [heq]
      refine ⟨(hterm a).1.add ih.1, ?_⟩
      rw [intervalIntegral.integral_add (hterm a).1 ih.1, (hterm a).2, ih.2, Finset.sum_insert has]
  exact hsum Finset.univ

/-- Helper: symmetric integral over `[0, 2*pi]` doubles `[0, pi]` for `x ↦ if x ≤ pi then h x else h
(2*pi - x)`. -/
private lemma circleAvgReal_symm_half (h : ℝ → ℝ) (hh : IntervalIntegrable h volume 0 Real.pi) :
    IntervalIntegrable (fun x => if x ≤ Real.pi then h x else h (2 * Real.pi - x)) volume 0 (2 *
      Real.pi) ∧
    circleAvgReal (fun x => if x ≤ Real.pi then h x else h (2 * Real.pi - x)) =
      Real.pi⁻¹ * ∫ x in (0 : ℝ)..Real.pi, h x := by
  set g : ℝ → ℝ := fun x => if x ≤ Real.pi then h x else h (2 * Real.pi - x)
  have h1 : IntervalIntegrable g volume 0 Real.pi :=
    intervalIntegrable_congr_Ioc Real.pi_pos.le hh fun x hx => by
      dsimp only [g]; split_ifs with hle
      · rfl
      · exact absurd hx.2 hle
  have h2_ref : IntervalIntegrable (fun x => h (2 * Real.pi - x)) volume Real.pi (2 * Real.pi) := by
    have := hh.comp_sub_left (2 * Real.pi)
    simpa [show 2 * Real.pi - Real.pi = Real.pi by ring, sub_zero] using this.symm
  have h2 : IntervalIntegrable g volume Real.pi (2 * Real.pi) :=
    intervalIntegrable_congr_Ioc (by linarith [Real.pi_pos]) h2_ref fun x hx => by
      dsimp only [g]; split_ifs with hle
      · linarith [hx.1]
      · rfl
  refine ⟨h1.trans h2, ?_⟩
  unfold circleAvgReal
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hI1 : ∫ x in (0 : ℝ)..Real.pi, g x = ∫ x in (0 : ℝ)..Real.pi, h x :=
    intervalIntegral.integral_congr fun x hx => by
      rw [Set.uIcc_of_le Real.pi_pos.le] at hx
      dsimp only [g]; split_ifs with hle
      · rfl
      · exact absurd hx.2 hle
  have hI2 : ∫ x in Real.pi..(2 * Real.pi), g x = ∫ x in (0 : ℝ)..Real.pi, h x := by
    have hc : ∫ x in Real.pi..(2 * Real.pi), g x = ∫ x in
      Real.pi..(2 * Real.pi), h (2 * Real.pi - x) :=
      intervalIntegral.integral_congr_ae (by
        filter_upwards with x hx
        rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hx
        dsimp only [g]; split_ifs with hle
        · linarith [hx.1]
        · rfl)
    rw [hc, intervalIntegral.integral_comp_sub_left h (2 * Real.pi)]
    simp [show 2 * Real.pi - Real.pi = Real.pi by ring]
  rw [hI1, hI2]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi]
  ring

/-- Key disjoint-bin identity: on `[0, pi]`, at most one bin `j : Fin sanovBins` contains `x`. -/
private lemma sanovHalf_apply_fun (F : ℝ → ℝ → ℝ) (hF0 : ∀ x, F 0 x = 0) (x : ℝ) :
    F (sanovHalf x) x =
      ∑ j : Fin sanovBins,
        if sanovNode j.1 ≤ x ∧ x < sanovNode (j.1 + 1) then F (sanovWeight j.1) x else 0 := by
  by_cases hex : ∃ j : Fin sanovBins, sanovNode j.1 ≤ x ∧ x < sanovNode (j.1 + 1)
  · obtain ⟨j₀, hj₀⟩ := hex
    have huniq : ∀ j : Fin sanovBins, (sanovNode j.1 ≤ x ∧ x < sanovNode (j.1 + 1)) ↔ j = j₀ := by
      intro j; constructor
      · intro hj
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · have hle : j.1 + 1 ≤ j₀.1 := hlt
          have hmono : sanovNode (j.1 + 1) ≤ sanovNode j₀.1 := by
            rcases eq_or_lt_of_le hle with heq | hlt2
            · rw [heq]
            · exact (sanovNode_strictMono hlt2 (by omega)).le
          linarith [hj.2, hj₀.1]
        · have hle : j₀.1 + 1 ≤ j.1 := hgt
          have hmono : sanovNode (j₀.1 + 1) ≤ sanovNode j.1 := by
            rcases eq_or_lt_of_le hle with heq | hlt2
            · rw [heq]
            · exact (sanovNode_strictMono hlt2 (by omega)).le
          linarith [hj₀.2, hj.1]
      · rintro rfl; exact hj₀
    have hval : sanovHalf x = sanovWeight j₀.1 := by
      unfold sanovHalf
      rw [Finset.sum_eq_single j₀]
      · simp only [hj₀, and_self, ↓reduceIte]
      · intro j _ hne; simp only [huniq j, hne, ↓reduceIte]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    rw [hval, Finset.sum_eq_single j₀]
    · simp only [hj₀, and_self, ↓reduceIte]
    · intro j _ hne; simp only [huniq j, hne, ↓reduceIte]
    · intro h; exact absurd (Finset.mem_univ j₀) h
  · push Not at hex
    have hval : sanovHalf x = 0 := by
      unfold sanovHalf
      refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs with h
      · exact absurd h.2 (not_lt.mpr (hex j h.1))
      · rfl
    rw [hval, hF0 x]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with h
    · exact absurd h.2 (not_lt.mpr (hex j h.1))
    · rfl

/-- Complete soundness of the 160-bin Sanov step witness `sanovDensity`:
1. Valid circle density (`IsCircleDensity sanovDensity`);
2. Vanishes near `pi` (so `0 < sanovDensity x → 0 < boxcarM2 x`);
3. `circleKL sanovDensity ≤ 404 / 10000`;
4. `circleAvgReal (fun x => sanovDensity x * log_2(boxcarM2 x)) - circleKL sanovDensity > 5202 /
10000`. -/
theorem sanovDensity_witness_bounds :
    IsCircleDensity sanovDensity ∧
    (∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi), 0 < sanovDensity x → 0 < boxcarM2 x) ∧
    IntervalIntegrable (fun x => sanovDensity x * Real.logb 2 (boxcarM2 x)) volume 0 (2 * Real.pi) ∧
    circleKL sanovDensity ≤ 404 / 10000 ∧
    (5202 / 10000 : ℝ) <
      circleAvgReal (fun x => sanovDensity x * Real.logb 2 (boxcarM2 x)) - circleKL sanovDensity :=
        by
  have hok := sanov_witness_dyad_ok
  have hSB : sanovBins = 160 := rfl
  have hmtot_pos : (0 : ℝ) < (sanovMtot : ℝ) := by norm_num
  have hden_pos : (0 : ℝ) < (sanovDen : ℝ) := by norm_num
  have hw_nn : ∀ j : Fin sanovBins, 0 ≤ sanovWeight j.1 := fun j => by
    unfold sanovWeight; positivity
  have hw_len : ∀ j : Fin sanovBins,
      (sanovNode (j.1 + 1) - sanovNode j.1) * sanovWeight j.1 =
      Real.pi * ((sanovMass j.1 : ℝ) / (sanovMtot : ℝ)) := fun j => by
    have hlt := (hok.2.1 j).2.1
    have hdiff_ne : (sanovQNum (j.1 + 1) : ℝ) - (sanovQNum j.1 : ℝ) ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast hlt.ne')
    unfold sanovNode sanovWeight
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hlt.le]
    field_simp [hden_pos.ne', hmtot_pos.ne', hdiff_ne]
  have hsum_mass : ∑ j : Fin sanovBins, (sanovMass j.1 : ℝ) = (sanovMtot : ℝ) := by
    have hfold : ∀ (m : ℕ) (f : ℕ → ℕ),
        Fin.foldl m (fun acc j => acc + f j.1) 0 = ∑ j : Fin m, f j.1 := by
      intro m f
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Fin.foldl_succ_last, Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc]
        rw [ih]
    have hnat : ∑ j : Fin sanovBins, sanovMass j.1 = sanovMtot := by
      rw [← hfold]; exact hok.1
    exact_mod_cast hnat
  -- 1. Nonnegativity & `0 < sanovDensity x → 0 < boxcarM2 x`:
  have hhalf_nn : ∀ x : ℝ, 0 ≤ sanovHalf x := fun x =>
    Finset.sum_nonneg fun j _ => by split_ifs; exacts [hw_nn j, le_rfl]
  have hdens_nn : ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi), 0 ≤ sanovDensity x := fun x _ => by
    unfold sanovDensity; split_ifs <;> exact hhalf_nn _
  have hhalf_pos_lt_pi : ∀ x : ℝ, 0 < sanovHalf x → 0 ≤ x ∧ x < Real.pi := fun x hx => by
    unfold sanovHalf at hx
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx.ne'
    split_ifs at hj with hmem
    · have h0 : 0 ≤ sanovNode j.1 := by unfold sanovNode; positivity
      have hq := (sanovPt_ok_all ⟨j.1 + 1, by omega⟩).2.1
      have hlt : sanovNode (j.1 + 1) < Real.pi := by
        unfold sanovNode
        have h1 : (sanovQNum (j.1 + 1) : ℝ) / (sanovDen : ℝ) < 1 :=
          (div_lt_one hden_pos).mpr (by exact_mod_cast hq)
        simpa using mul_lt_mul_of_pos_right h1 Real.pi_pos
      exact ⟨h0.trans hmem.1, hmem.2.trans hlt⟩
    · exact absurd rfl hj
  have hpos_M2 : ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi), 0 < sanovDensity x → 0 < boxcarM2 x := by
    intro x _ hpos
    have hM2_eq : ∀ y : ℝ, boxcarM2 y = 4 * (Real.cos (y / 2)) ^ 2 := fun y => by
      unfold boxcarM2
      have := Real.cos_two_mul (y / 2)
      rw [show 2 * (y / 2) = y by ring] at this; linarith
    unfold sanovDensity at hpos
    split_ifs at hpos with hle
    · obtain ⟨h0, hlt⟩ := hhalf_pos_lt_pi x hpos
      have hc := Real.cos_pos_of_mem_Ioo (x := x / 2) ⟨by linarith [Real.pi_pos], by linarith⟩
      rw [hM2_eq x]; positivity
    · obtain ⟨h0, hlt⟩ := hhalf_pos_lt_pi (2 * Real.pi - x) hpos
      have hc := Real.cos_pos_of_mem_Ioo (x := (2 * Real.pi - x) / 2) ⟨by linarith [Real.pi_pos], by
        linarith⟩
      have hsym : boxcarM2 x = boxcarM2 (2 * Real.pi - x) := by
        unfold boxcarM2; rw [Real.cos_two_pi_sub]
      rw [hsym, hM2_eq (2 * Real.pi - x)]; positivity
  -- 2. Integrability & `circleAvgReal sanovDensity = 1`:
  have h1_bins := integral_sanovBins (fun j _ => sanovWeight j) (fun _ => intervalIntegrable_const)
  have h1_sym := circleAvgReal_symm_half sanovHalf h1_bins.1
  have havg1 : circleAvgReal sanovDensity = 1 := by
    change circleAvgReal (fun x => if x ≤ Real.pi then sanovHalf x else sanovHalf (2 * Real.pi -
      x)) = 1
    rw [h1_sym.2]
    unfold sanovHalf
    rw [h1_bins.2]
    have hsum_eq : ∑ j : Fin sanovBins, ∫ _ in (sanovNode j.1)..(sanovNode (j.1 + 1)),
      sanovWeight j.1 =
        Real.pi := by
      simp_rw [intervalIntegral.integral_const, smul_eq_mul, hw_len, ← Finset.mul_sum,
        ← Finset.sum_div, hsum_mass, div_self hmtot_pos.ne', mul_one]
    rw [hsum_eq, inv_mul_cancel₀ Real.pi_pos.ne']
  -- 3. `circleKL sanovDensity` integrability & Dyad enclosure (`<= 404/10000`):
  have hkl_half : (fun x => sanovHalf x * Real.logb 2 (sanovHalf x)) =
      fun x => ∑ j : Fin sanovBins,
        if sanovNode j.1 ≤ x ∧ x < sanovNode (j.1 + 1)
        then sanovWeight j.1 * Real.logb 2 (sanovWeight j.1) else 0 :=
    funext fun x => sanovHalf_apply_fun (fun v _ => v * Real.logb 2 v) (fun _ => by simp) x
  have hkl_bins := integral_sanovBins (fun j _ => sanovWeight j * Real.logb 2 (sanovWeight j))
    (fun _ => intervalIntegrable_const)
  have hkl_sym_eq : (fun x => sanovDensity x * Real.logb 2 (sanovDensity x)) =
      fun x => if x ≤ Real.pi then sanovHalf x * Real.logb 2 (sanovHalf x)
               else sanovHalf (2 * Real.pi - x) * Real.logb 2 (sanovHalf (2 * Real.pi - x)) := by
    funext x; unfold sanovDensity; split_ifs <;> rfl
  have hkl_sym := circleAvgReal_symm_half (fun x => sanovHalf x * Real.logb 2 (sanovHalf x))
    (by rw [hkl_half]; exact hkl_bins.1)
  have hkl_eq : circleKL sanovDensity =
      ∑ j : Fin sanovBins, ((sanovMass j.1 : ℝ) / (sanovMtot : ℝ)) *
        Real.logb 2 (sanovWeight j.1) := by
    unfold circleKL
    rw [hkl_sym_eq, hkl_sym.2, hkl_half, hkl_bins.2]
    have hterm_eq : ∀ j : Fin sanovBins,
        ∫ _ in (sanovNode j.1)..(sanovNode (j.1 + 1)),
          sanovWeight j.1 * Real.logb 2 (sanovWeight j.1) =
        Real.pi * (((sanovMass j.1 : ℝ) / (sanovMtot : ℝ)) * Real.logb 2 (sanovWeight j.1)) :=
          fun j => by
      rw [intervalIntegral.integral_const, smul_eq_mul, ← mul_assoc, hw_len j]; ring
    simp_rw [hterm_eq, ← Finset.mul_sum]
    rw [← mul_assoc, inv_mul_cancel₀ Real.pi_pos.ne', one_mul]
  have hkl_mem : sanovKL.Mem (circleKL sanovDensity) := by
    rw [hkl_eq]
    unfold sanovKL
    refine dFoldAdd_mem fun j => ?_
    unfold sanovBinKL
    have hj := hok.2.1 j
    have hlen_pos : 0 < sanovMtot * (sanovQNum (j.1 + 1) - sanovQNum j.1) :=
      Nat.mul_pos (by norm_num) (Nat.sub_pos_of_lt hj.2.1)
    have hp_mem : (dOfRat (sanovMass j.1 : ℤ) sanovMtot).Mem ((sanovMass j.1 : ℝ) /
      (sanovMtot : ℝ)) := by
      simpa using dOfRat_mem (p := (sanovMass j.1 : ℤ)) (q := sanovMtot) (by norm_num)
    have hw_mem : (dOfRat ((sanovMass j.1 * sanovDen : ℕ) : ℤ)
        (sanovMtot * (sanovQNum (j.1 + 1) - sanovQNum j.1))).Mem (sanovWeight j.1) := by
      unfold sanovWeight
      simpa using dOfRat_mem (p := ((sanovMass j.1 * sanovDen : ℕ) : ℤ)) hlen_pos
    exact dMul_mem hp_mem (dLog2_mem hw_mem hj.2.2)
  have hkl_le : circleKL sanovDensity ≤ 404 / 10000 := by
    refine hkl_mem.2.trans ?_
    rw [div_le_div_iff₀ dscale_pos (by norm_num)]
    exact_mod_cast hok.2.2.1
  -- 4. `E[log_2 M^2]` integrability & lower bound via concavity trapezoid + `sanovELb`:
  have hm2_half : (fun x => sanovHalf x * Real.logb 2 (boxcarM2 x)) =
      fun x => ∑ j : Fin sanovBins,
        if sanovNode j.1 ≤ x ∧ x < sanovNode (j.1 + 1)
        then sanovWeight j.1 * Real.logb 2 (boxcarM2 x) else 0 :=
    funext fun x => sanovHalf_apply_fun (fun v y => v * Real.logb 2 (boxcarM2 y)) (fun _ => by
      simp) x
  have hm2_bin_int : ∀ j : Fin sanovBins,
      IntervalIntegrable (fun x => sanovWeight j.1 * Real.logb 2 (boxcarM2 x))
        volume (sanovNode j.1) (sanovNode (j.1 + 1)) := fun j => by
    have hab : sanovNode j.1 < sanovNode (j.1 + 1) :=
      sanovNode_strictMono (Nat.lt_succ_self j.1) (by omega)
    have ha0 : 0 ≤ sanovNode j.1 := by unfold sanovNode; positivity
    have hbpi : sanovNode (j.1 + 1) < Real.pi := by
      unfold sanovNode
      have hq := (sanovPt_ok_all ⟨j.1 + 1, by omega⟩).2.1
      have h1 : (sanovQNum (j.1 + 1) : ℝ) / (sanovDen : ℝ) < 1 :=
        (div_lt_one hden_pos).mpr (by exact_mod_cast hq)
      simpa using mul_lt_mul_of_pos_right h1 Real.pi_pos
    have hcont : ContinuousOn (fun x => sanovWeight j.1 * Real.logb 2 (boxcarM2 x))
        (Set.Icc (sanovNode j.1) (sanovNode (j.1 + 1))) := by
      have hM2_pos : ∀ x ∈ Set.Icc (sanovNode j.1) (sanovNode (j.1 + 1)), 0 < boxcarM2 x :=
        fun x hx => by
        have hcos := Real.cos_pos_of_mem_Ioo (x := x / 2) ⟨by linarith [hx.1, Real.pi_pos], by
          linarith [hx.2]⟩
        have hM2_eq : boxcarM2 x = 4 * (Real.cos (x / 2)) ^ 2 := by
          unfold boxcarM2
          have := Real.cos_two_mul (x / 2); rw [show 2 * (x / 2) = x by ring] at this; linarith
        rw [hM2_eq]; positivity
      have hcontM : Continuous boxcarM2 := continuous_const.add
        (continuous_const.mul Real.continuous_cos)
      exact continuousOn_const.mul
        ((hcontM.continuousOn.log fun x hx => (hM2_pos x hx).ne').div_const (Real.log 2))
    exact hcont.intervalIntegrable_of_Icc hab.le
  have hm2_bins := integral_sanovBins (fun j x => sanovWeight j *
    Real.logb 2 (boxcarM2 x)) hm2_bin_int
  have hm2_sym_eq : (fun x => sanovDensity x * Real.logb 2 (boxcarM2 x)) =
      fun x => if x ≤ Real.pi then sanovHalf x * Real.logb 2 (boxcarM2 x)
               else sanovHalf (2 * Real.pi - x) * Real.logb 2 (boxcarM2 (2 * Real.pi - x)) := by
    funext x; unfold sanovDensity; split_ifs with hle
    · rfl
    · have hcos : boxcarM2 (2 * Real.pi - x) = boxcarM2 x := by
        unfold boxcarM2; rw [Real.cos_two_pi_sub]
      rw [hcos]
  have hm2_sym := circleAvgReal_symm_half (fun x => sanovHalf x * Real.logb 2 (boxcarM2 x))
    (by rw [hm2_half]; exact hm2_bins.1)
  have hELb_le : (sanovELb.lo : ℝ) / (DSCALE : ℝ) ≤
      circleAvgReal (fun x => sanovDensity x * Real.logb 2 (boxcarM2 x)) := by
    -- Real trapezoid sum `E_trap`:
    set E_trap : ℝ := ∑ j : Fin sanovBins,
      ((sanovMass j.1 : ℝ) / (sanovMtot : ℝ)) *
        ((Real.logb 2 (boxcarM2 (sanovNode j.1)) + Real.logb 2 (boxcarM2 (sanovNode (j.1 +
          1)))) / 2)
    have htrap_le_avg : E_trap ≤ circleAvgReal (fun x =>
      sanovDensity x * Real.logb 2 (boxcarM2 x)) := by
      rw [hm2_sym_eq, hm2_sym.2, hm2_half, hm2_bins.2]
      rw [← mul_le_mul_iff_right₀ Real.pi_pos, ← mul_assoc, mul_inv_cancel₀ Real.pi_pos.ne',
        one_mul,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [intervalIntegral.integral_const_mul]
      have ha0 : 0 ≤ sanovNode j.1 := by unfold sanovNode; positivity
      have hab : sanovNode j.1 < sanovNode (j.1 + 1) :=
        sanovNode_strictMono (Nat.lt_succ_self j.1) (by omega)
      have hbpi : sanovNode (j.1 + 1) < Real.pi := by
        unfold sanovNode
        have hq := (sanovPt_ok_all ⟨j.1 + 1, by omega⟩).2.1
        have h1 : (sanovQNum (j.1 + 1) : ℝ) / (sanovDen : ℝ) < 1 :=
          (div_lt_one hden_pos).mpr (by exact_mod_cast hq)
        simpa using mul_lt_mul_of_pos_right h1 Real.pi_pos
      have hhh := mul_le_mul_of_nonneg_left (integral_logb_boxcarM2_ge_trap ha0 hab hbpi) (hw_nn j)
      have hlhs : Real.pi * (((sanovMass j.1 : ℝ) / (sanovMtot : ℝ)) *
            ((Real.logb 2 (boxcarM2 (sanovNode j.1)) + Real.logb 2 (boxcarM2 (sanovNode (j.1 +
              1)))) / 2)) =
          sanovWeight j.1 * ((sanovNode (j.1 + 1) - sanovNode j.1) *
            ((Real.logb 2 (boxcarM2 (sanovNode j.1)) + Real.logb 2 (boxcarM2 (sanovNode (j.1 +
              1)))) / 2)) := by
        rw [← mul_assoc (sanovWeight j.1), mul_comm (sanovWeight j.1), hw_len j]; ring
      linarith
    -- Now show `(sanovELb.lo : ℝ) / DSCALE ≤ E_trap` by `dFoldAdd_mem` on the lower-endpoint real
    -- sum!
    set E_lo : ℝ := ∑ j : Fin sanovBins,
      ((sanovMass j.1 : ℝ) / (sanovMtot : ℝ)) *
        ((((sanovLog2M2Fn j.1).lo : ℝ) / (DSCALE : ℝ) +
          ((sanovLog2M2Fn (j.1 + 1)).lo : ℝ) / (DSCALE : ℝ)) / 2)
    have hELb_mem : sanovELb.Mem E_lo := by
      unfold sanovELb
      refine dFoldAdd_mem fun j => ?_
      unfold sanovBinELb
      have hp_mem : (dOfRat (sanovMass j.1 : ℤ) sanovMtot).Mem ((sanovMass j.1 : ℝ) /
        (sanovMtot : ℝ)) := by
        simpa using dOfRat_mem (p := (sanovMass j.1 : ℤ)) (q := sanovMtot) (by norm_num)
      have hlo1 : (sanovLog2M2Fn j.1).Mem (((sanovLog2M2Fn j.1).lo : ℝ) / (DSCALE : ℝ)) :=
        ⟨le_rfl, div_le_div_of_nonneg_right (Int.cast_le.mpr (sanovLog2M2Fn_valid ⟨j.1, by
          omega⟩)) dscale_pos.le⟩
      have hlo2 : (sanovLog2M2Fn (j.1 + 1)).Mem (((sanovLog2M2Fn (j.1 +
        1)).lo : ℝ) / (DSCALE : ℝ)) :=
        ⟨le_rfl, div_le_div_of_nonneg_right (Int.cast_le.mpr (sanovLog2M2Fn_valid ⟨j.1 + 1, by
          omega⟩)) dscale_pos.le⟩
      exact dMul_mem hp_mem (dDivNat_mem (n := 2) (dAdd_mem hlo1 hlo2) (by norm_num))
    have hElo_le_trap : E_lo ≤ E_trap := by
      refine Finset.sum_le_sum fun j _ => ?_
      refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (add_le_add (sanovLog2M2Fn_lo_le ⟨j.1, by omega⟩)
          (sanovLog2M2Fn_lo_le ⟨j.1 + 1, by omega⟩)) (by norm_num)) (by positivity)
    exact (hELb_mem.1.trans hElo_le_trap).trans htrap_le_avg
  have hdiff_gt : (5202 / 10000 : ℝ) <
      circleAvgReal (fun x => sanovDensity x * Real.logb 2 (boxcarM2 x)) - circleKL sanovDensity :=
        by
    have hsub_lo : ((dSub sanovELb sanovKL).lo : ℝ) / (DSCALE : ℝ) ≤
        (sanovELb.lo : ℝ) / (DSCALE : ℝ) - (sanovKL.hi : ℝ) / (DSCALE : ℝ) := by
      unfold dSub; simp only [Int.cast_sub, sub_div, le_rfl]
    have h5202 : (5202 / 10000 : ℝ) < ((dSub sanovELb sanovKL).lo : ℝ) / (DSCALE : ℝ) := by
      rw [div_lt_div_iff₀ (by norm_num) dscale_pos]
      exact_mod_cast hok.2.2.2
    linarith [hkl_mem.2]
  exact ⟨⟨hdens_nn, h1_sym.1, by rw [hkl_sym_eq]; exact hkl_sym.1, havg1⟩,
    hpos_M2, by rw [hm2_sym_eq]; exact hm2_sym.1, hkl_le, hdiff_gt⟩

/-! ### Part 4: Headline Theorem 3 (`explicit_alias_sanov_barrier`) -/

/-- Helper: integrability of `p * u` when `p` is `sanovDensity` and `u` is continuous on `[0,
2*pi]`. -/
lemma sanovDensity_mul_continuous_integrable {u : ℝ → ℝ} (hu : Continuous u) :
    IntervalIntegrable (fun x => sanovDensity x * u x) volume 0 (2 * Real.pi) := by
  have hhalf_mul : ∀ (v : ℝ → ℝ), Continuous v →
      IntervalIntegrable (fun x => sanovHalf x * v x) volume 0 Real.pi := fun v hv => by
    have heq : (fun x => sanovHalf x * v x) =
        fun x => ∑ j : Fin sanovBins,
          if sanovNode j.1 ≤ x ∧ x < sanovNode (j.1 + 1) then sanovWeight j.1 * v x else 0 :=
      funext fun x => sanovHalf_apply_fun (fun w y => w * v y) (fun _ => by simp) x
    rw [heq]
    exact (integral_sanovBins (fun j x => sanovWeight j * v x)
      fun j => (hv.const_mul _).intervalIntegrable _ _).1
  have h1 : IntervalIntegrable (fun x => sanovDensity x * u x) volume 0 Real.pi :=
    intervalIntegrable_congr_Ioc Real.pi_pos.le (hhalf_mul u hu) fun x hx => by
      unfold sanovDensity; split_ifs with hle
      · rfl
      · exact absurd hx.2 hle
  have h2_ref : IntervalIntegrable (fun x => sanovHalf (2 * Real.pi - x) * u x) volume Real.pi (2 *
    Real.pi) := by
    have hv : Continuous (fun y => u (2 * Real.pi - y)) :=
      hu.comp (continuous_const.sub continuous_id)
    have hbase := (hhalf_mul (fun y => u (2 * Real.pi - y)) hv).comp_sub_left (2 * Real.pi)
    have hsub : (fun x => sanovHalf (2 * Real.pi - x) * u (2 * Real.pi - (2 * Real.pi - x))) =
        fun x => sanovHalf (2 * Real.pi - x) * u x := funext fun x => by
      rw [show 2 * Real.pi - (2 * Real.pi - x) = x by ring]
    rw [hsub] at hbase
    simpa [show 2 * Real.pi - Real.pi = Real.pi by ring, sub_zero] using hbase.symm
  have h2 : IntervalIntegrable (fun x => sanovDensity x * u x) volume Real.pi (2 * Real.pi) :=
    intervalIntegrable_congr_Ioc (by linarith [Real.pi_pos]) h2_ref fun x hx => by
      unfold sanovDensity; split_ifs with hle
      · linarith [hx.1]
      · rfl
  exact h1.trans h2

/-- Core variational bridge: if a circle density `p` satisfies `1 - tau < E_p[log_2 M^2] - KL(p) +
c*(eta - tau - KL(p))`,
then BOTH the Holder-optimal barrier AND the universal Sanov-`u` barrier strictly exceed `1 - tau`.
-/
private lemma barrier_from_density {p : ℝ → ℝ} {tau eta c : ℝ}
    (hc : 0 ≤ c) (hp : IsCircleDensity p)
    (hpM2_pos : ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi), 0 < p x → 0 < boxcarM2 x)
    (hpM2_int : IntervalIntegrable (fun x => p x * Real.logb 2 (boxcarM2 x)) volume 0 (2 * Real.pi))
    (hp_mul_cont : ∀ u : ℝ → ℝ, Continuous u →
      IntervalIntegrable (fun x => p x * u x) volume 0 (2 * Real.pi))
    (hstrict : 1 - tau <
      circleAvgReal (fun x => p x * Real.logb 2 (boxcarM2 x)) - circleKL p +
        c * ((eta - tau) - circleKL p)) :
    1 - tau < c * (eta - tau) +
      (c + 1) * Real.logb 2 (circleAvgReal (fun x => (boxcarM2 x) ^ (1 / (c + 1)))) ∧
    (∀ u : ℝ → ℝ, Continuous u →
      circleAvgReal (fun x => p x * u x) ≤ circleKL p →
      1 - tau < Real.logb 2 (circleAvgReal (fun x =>
        boxcarM2 x * (2 : ℝ) ^ (c * ((eta - tau) - u x))))) := by
  have hc1_pos : 0 < c + 1 := by linarith
  have hM2_nn : ∀ x : ℝ, 0 ≤ boxcarM2 x := fun x => by
    unfold boxcarM2; linarith [Real.neg_one_le_cos x]
  have hM2_cont : Continuous boxcarM2 := continuous_const.add
    (continuous_const.mul Real.continuous_cos)
  constructor
  · -- Part 1: Optimal-`u` Holder barrier via `W x = (boxcarM2 x)^(1/(c+1))`
    set W : ℝ → ℝ := fun x => (boxcarM2 x) ^ (1 / (c + 1))
    have hW_nn : ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi), 0 ≤ W x := fun x _ =>
      Real.rpow_nonneg (hM2_nn x) _
    have hW_pos : ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi), 0 < p x → 0 < W x := fun x hx hpx =>
      Real.rpow_pos_of_pos (hpM2_pos x hx hpx) _
    have hW_cont : Continuous W := hM2_cont.rpow_const fun _ => Or.inr (by positivity)
    have hZ_pos : 0 < circleAvgReal W := by
      unfold circleAvgReal
      refine mul_pos (inv_pos.mpr two_pi_pos) ?_
      have hsub : 0 < ∫ x in (0 : ℝ)..(Real.pi / 2), W x := by
        have hpos_on : ∀ x ∈ Set.Icc (0 : ℝ) (Real.pi / 2), (2 : ℝ) ^ (1 / (c + 1)) ≤ W x :=
          fun x hx => by
          refine Real.rpow_le_rpow (by norm_num) ?_ (by positivity)
          unfold boxcarM2
          linarith [Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩]
        have hmono := intervalIntegral.integral_mono_on (by positivity)
          (intervalIntegrable_const (μ := volume)) (hW_cont.intervalIntegrable _ _) hpos_on
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
        exact lt_of_lt_of_le (mul_pos (by positivity) (Real.rpow_pos_of_pos (by norm_num) _)) hmono
      have hrest : 0 ≤ ∫ x in (Real.pi / 2)..(2 * Real.pi), W x :=
        intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun x _ =>
          Real.rpow_nonneg (hM2_nn x) _
      rw [← intervalIntegral.integral_add_adjacent_intervals (hW_cont.intervalIntegrable _ _)
        (hW_cont.intervalIntegrable _ _)]
      linarith
    have hlogW_eq : ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        p x * Real.logb 2 (W x) = (1 / (c + 1)) * (p x * Real.logb 2 (boxcarM2 x)) := fun x hx => by
      rcases eq_or_lt_of_le (hp.1 x hx) with h0 | hpx
      · rw [← h0]; simp
      · have hmp := hpM2_pos x hx hpx
        dsimp only [W]
        rw [Real.logb_rpow_eq_mul_logb_of_pos hmp]; ring
    have hpW_int : IntervalIntegrable (fun x => p x * Real.logb 2 (W x)) volume 0 (2 * Real.pi) :=
      intervalIntegrable_congr_Ioc two_pi_pos.le (hpM2_int.const_mul (1 / (c + 1))) fun x hx =>
        (hlogW_eq x ⟨hx.1.le, hx.2⟩).symm
    have havgW_eq : circleAvgReal (fun x => p x * Real.logb 2 (W x)) =
        (1 / (c + 1)) * circleAvgReal (fun x => p x * Real.logb 2 (boxcarM2 x)) := by
      unfold circleAvgReal
      have hc_int : ∫ x in (0 : ℝ)..(2 * Real.pi), p x * Real.logb 2 (W x) =
          ∫ x in (0 : ℝ)..(2 * Real.pi), (1 / (c + 1)) * (p x * Real.logb 2 (boxcarM2 x)) :=
        intervalIntegral.integral_congr fun x hx => by
          rw [Set.uIcc_of_le two_pi_pos.le] at hx; exact hlogW_eq x hx
      rw [hc_int, intervalIntegral.integral_const_mul]; ring
    have hgibbs := gibbs_variational_lower_bound hp hW_nn hW_pos
      (hW_cont.intervalIntegrable _ _) hpW_int hZ_pos
    rw [havgW_eq] at hgibbs
    have hmul := mul_le_mul_of_nonneg_left hgibbs hc1_pos.le
    have hlhs : (c + 1) * (1 / (c + 1) * circleAvgReal (fun x =>
      p x * Real.logb 2 (boxcarM2 x)) - circleKL p) +
        c * (eta - tau) =
        circleAvgReal (fun x => p x * Real.logb 2 (boxcarM2 x)) - circleKL p +
          c * ((eta - tau) - circleKL p) := by
      field_simp [hc1_pos.ne']; ring
    linarith
  · -- Part 2: Universal Sanov-`u` barrier via `W x = boxcarM2 x * 2^(c * ((eta - tau) - u x))`
    intro u hu_cont hsanov
    set W : ℝ → ℝ := fun x => boxcarM2 x * (2 : ℝ) ^ (c * ((eta - tau) - u x))
    have hW_nn : ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi), 0 ≤ W x := fun x _ =>
      mul_nonneg (hM2_nn x) (Real.rpow_nonneg (by norm_num) _)
    have hW_pos : ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi), 0 < p x → 0 < W x := fun x hx hpx =>
      mul_pos (hpM2_pos x hx hpx) (Real.rpow_pos_of_pos (by norm_num) _)
    have hW_cont : Continuous W :=
      hM2_cont.mul (continuous_const.rpow (continuous_const.mul (continuous_const.sub hu_cont))
        fun _ => Or.inl (by norm_num))
    have hZ_pos : 0 < circleAvgReal W := by
      unfold circleAvgReal
      refine mul_pos (inv_pos.mpr two_pi_pos) ?_
      obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b :=
        Real.pi / 2)).exists_bound_of_continuousOn
        hu_cont.continuousOn
      have hsub : 0 < ∫ x in (0 : ℝ)..(Real.pi / 2), W x := by
        have hpos_on : ∀ x ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
            2 * (2 : ℝ) ^ (c * ((eta - tau) - M)) ≤ W x := fun x hx => by
          have hm2 : 2 ≤ boxcarM2 x := by
            unfold boxcarM2
            linarith [Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩]
          have huM : u x ≤ M := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM x hx)
          exact mul_le_mul hm2 (Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (mul_le_mul_of_nonneg_left (by linarith) hc))
            (Real.rpow_nonneg (by norm_num) _) (by linarith)
        have hmono := intervalIntegral.integral_mono_on (by positivity)
          (intervalIntegrable_const (μ := volume)) (hW_cont.intervalIntegrable _ _) hpos_on
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
        exact lt_of_lt_of_le (mul_pos (by positivity) (mul_pos (by norm_num)
          (Real.rpow_pos_of_pos (by norm_num) _))) hmono
      have hrest : 0 ≤ ∫ x in (Real.pi / 2)..(2 * Real.pi), W x :=
        intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun x _ =>
          mul_nonneg (hM2_nn x) (Real.rpow_nonneg (by norm_num) _)
      rw [← intervalIntegral.integral_add_adjacent_intervals (hW_cont.intervalIntegrable _ _)
        (hW_cont.intervalIntegrable _ _)]
      linarith
    have hlogW_eq : ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        p x * Real.logb 2 (W x) =
        p x * Real.logb 2 (boxcarM2 x) + (c * (eta - tau)) * p x - c * (p x * u x) := fun x hx => by
      rcases eq_or_lt_of_le (hp.1 x hx) with h0 | hpx
      · rw [← h0]; simp
      · have hmp := hpM2_pos x hx hpx
        dsimp only [W]
        rw [Real.logb_mul hmp.ne' (Real.rpow_pos_of_pos (by norm_num) _).ne',
          Real.logb_rpow (by norm_num) (by norm_num)]
        ring
    have hpu_int := hp_mul_cont u hu_cont
    have hpW_int : IntervalIntegrable (fun x => p x * Real.logb 2 (W x)) volume 0 (2 * Real.pi) :=
      intervalIntegrable_congr_Ioc two_pi_pos.le
        ((hpM2_int.add (hp.2.1.const_mul (c * (eta - tau)))).sub (hpu_int.const_mul c)) fun x hx =>
        (hlogW_eq x ⟨hx.1.le, hx.2⟩).symm
    have havgW_eq : circleAvgReal (fun x => p x * Real.logb 2 (W x)) =
        circleAvgReal (fun x => p x * Real.logb 2 (boxcarM2 x)) +
        c * (eta - tau) - c * circleAvgReal (fun x => p x * u x) := by
      unfold circleAvgReal
      have hc_int : ∫ x in (0 : ℝ)..(2 * Real.pi), p x * Real.logb 2 (W x) =
          ∫ x in (0 : ℝ)..(2 * Real.pi),
            (p x * Real.logb 2 (boxcarM2 x) + (c * (eta - tau)) * p x - c * (p x * u x)) :=
        intervalIntegral.integral_congr fun x hx => by
          rw [Set.uIcc_of_le two_pi_pos.le] at hx; exact hlogW_eq x hx
      rw [hc_int, intervalIntegral.integral_sub (hpM2_int.add (hp.2.1.const_mul _))
        (hpu_int.const_mul _),
        intervalIntegral.integral_add hpM2_int (hp.2.1.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have hp1 : (2 * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi), p x = 1 := hp.2.2.2
      calc
        (2 * Real.pi)⁻¹ * ((∫ x in (0 : ℝ)..(2 * Real.pi), p x * Real.logb 2 (boxcarM2 x)) +
              (c * (eta - tau)) * (∫ x in (0 : ℝ)..(2 * Real.pi), p x) -
              c * ∫ x in (0 : ℝ)..(2 * Real.pi), p x * u x)
            = (2 * Real.pi)⁻¹ * (∫ x in (0 : ℝ)..(2 * Real.pi), p x * Real.logb 2 (boxcarM2 x)) +
              (c * (eta - tau)) * ((2 * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi), p x) -
              c * ((2 * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi), p x * u x) := by ring
        _ = (2 * Real.pi)⁻¹ * (∫ x in (0 : ℝ)..(2 * Real.pi), p x * Real.logb 2 (boxcarM2 x)) +
              c * (eta - tau) - c * ((2 * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi), p x * u x) :=
                by
              rw [hp1, mul_one]
    have hgibbs := gibbs_variational_lower_bound hp hW_nn hW_pos
      (hW_cont.intervalIntegrable _ _) hpW_int hZ_pos
    rw [havgW_eq] at hgibbs
    have hc_sanov := mul_le_mul_of_nonneg_left hsanov hc
    linarith

/-- **Headline Theorem 3: Explicit-Alias Sanov Information-Theoretic Barrier (`tau >= 0.4798`).**
For ALL `0 < tau <= 4798 / 10000`, ALL `eta >= 1 - tau` (the explicit-alias constraint), and
ALL `c >= 0`:
1. The Holder-sharp optimal-`u` lower bound strictly exceeds `1 - tau`:
   `1 - tau < c * (eta - tau) + (c + 1) * log_2(circleAvgReal ((2 + 2 cos x)^(1/(c+1))))`;
2. For EVERY continuous function `u : ℝ → ℝ` satisfying the 2-way LSF Sanov inequality
   `forall p, IsCircleDensity p -> E_p[u] <= KL(p)` (and in particular for EVERY continuous
   positive 2-way LSF triple `(f_*, g_*, K)` via `two_way_lsf_sanov_bound`), the first filtering
   moment strictly exceeds `1 - tau`:
   `1 - tau < log_2(circleAvgReal ((2 + 2 cos x) * 2^(c * ((eta - tau) - u x))))`!

Hence NO 2-way LSF filtering scheme obeying `eta >= 1 - tau` can achieve `tau <= 0.4798`! -/
theorem explicit_alias_sanov_barrier {tau eta c : ℝ}
    (htau_pos : 0 < tau) (htau_le : tau ≤ 4798 / 10000)
    (heta : 1 - tau ≤ eta) (hc : 0 ≤ c) :
    1 - tau < c * (eta - tau) +
      (c + 1) * Real.logb 2 (circleAvgReal (fun x => (boxcarM2 x) ^ (1 / (c + 1)))) ∧
    (∀ u : ℝ → ℝ, Continuous u →
      (∀ p : ℝ → ℝ, IsCircleDensity p →
        IntervalIntegrable (fun x => p x * u x) volume 0 (2 * Real.pi) →
        circleAvgReal (fun x => p x * u x) ≤ circleKL p) →
      1 - tau < Real.logb 2 (circleAvgReal (fun x =>
        boxcarM2 x * (2 : ℝ) ^ (c * ((eta - tau) - u x))))) := by
  by_cases hc_half : c ≤ 1 / 2
  · -- Case 1: `0 <= c <= 1 / 2`, certified by `sanovP1(x) = 1 + cos x`!
    obtain ⟨hIntM2, hdiff, hkl⟩ := sanovP1_witness_bounds
    have hstrict : 1 - tau <
        circleAvgReal (fun x => sanovP1 x * Real.logb 2 (boxcarM2 x)) - circleKL sanovP1 +
          c * ((eta - tau) - circleKL sanovP1) := by
      rw [hdiff]
      have h1 : 1 - 2 * tau - 3 / 4 < (eta - tau) - circleKL sanovP1 := by linarith
      rcases eq_or_lt_of_le hc with rfl | hc_pos
      · linarith
      · have h2 := mul_lt_mul_of_pos_left h1 hc_pos
        have h3 : 0 ≤ (1 - 2 * c) * tau := mul_nonneg (by linarith) htau_pos.le
        linarith
    have hb := barrier_from_density hc sanovP1_isCircleDensity
      (fun x _ hpos => by
        have hm2 : boxcarM2 x = 2 * sanovP1 x := by unfold boxcarM2 sanovP1; ring
        linarith)
      hIntM2
      (fun u hu => ((continuous_const.add Real.continuous_cos).mul hu).intervalIntegrable _ _)
      hstrict
    exact ⟨hb.1, fun u hu hsan => hb.2 u hu
      (hsan sanovP1 sanovP1_isCircleDensity
        (((continuous_const.add Real.continuous_cos).mul hu).intervalIntegrable _ _))⟩
  · -- Case 2: `1 / 2 < c`, certified by the 160-bin step witness `sanovDensity`!
    push Not at hc_half
    obtain ⟨hD, hposM2, hIntM2, hkl_le, hdiff_gt⟩ := sanovDensity_witness_bounds
    have hstrict : 1 - tau <
        circleAvgReal (fun x => sanovDensity x * Real.logb 2 (boxcarM2 x)) - circleKL sanovDensity +
          c * ((eta - tau) - circleKL sanovDensity) := by
      have hgap_nn : 0 ≤ (eta - tau) - circleKL sanovDensity := by linarith
      have h1 : (1 / 2 : ℝ) * ((eta - tau) - circleKL sanovDensity) ≤
          c * ((eta - tau) - circleKL sanovDensity) :=
        mul_le_mul_of_nonneg_right hc_half.le hgap_nn
      have h2 : (1 / 2 : ℝ) * (1 - 2 * tau - 404 / 10000) ≤
          (1 / 2 : ℝ) * ((eta - tau) - circleKL sanovDensity) := by linarith
      linarith
    have hb := barrier_from_density hc hD hposM2 hIntM2
      (fun u hu => sanovDensity_mul_continuous_integrable hu) hstrict
    exact ⟨hb.1, fun u hu hsan => hb.2 u hu
      (hsan sanovDensity hD (sanovDensity_mul_continuous_integrable hu))⟩

end Papers.subset_sum_product_0488


