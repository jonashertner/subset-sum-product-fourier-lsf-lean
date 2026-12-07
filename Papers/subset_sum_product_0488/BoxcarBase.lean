module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Papers.subset_sum_product_0488.AnalyticTrapezoid
public import Papers.subset_sum_product_0488.BoxcarScalars

/-!
# Boxcar-10 Base Functions, Soundness Bridge & Appendix A.3 Inner Quadrature Errors

Defines the Boxcar-10 complex and real trigonometric densities, proves entirety, periodicity,
even symmetry, dyadic soundness from `BoxcarTables` / `BoxcarScalars`, and Appendix A.3
inner quadrature and MVT error bounds.
-/

@[expose] public section

namespace Papers.subset_sum_product_0488

open scoped BigOperators

/-! ### Part 1: Boxcar-10 Complex & Real Functions, Entirety, Periodicity & Symmetry -/

/-- Boxcar-10 tilting exponent `kappa = 1.034`. -/
noncomputable def boxcarKappa : ℝ := 1034 / 1000
/-- Squared circle Fourier modulus `M^2(x) = 2 + 2 * cos x`. -/
noncomputable def boxcarM2 (x : ℝ) : ℝ := 2 + 2 * Real.cos x

/-- Complex-analytic Boxcar-10 left log-density polynomial `R(z)`. -/
noncomputable def boxcarRC (z : ℂ) : ℂ :=
  ∑ j : Fin 10, ((boxcarRCoeff j.1 : ℂ) / 1000) * Complex.cos (((j.1 + 1 : ℕ) : ℂ) * z)

/-- Complex-analytic Boxcar-10 right log-density polynomial `S(z)`. -/
noncomputable def boxcarSC (z : ℂ) : ℂ :=
  ∑ j : Fin 10, ((boxcarSCoeff j.1 : ℂ) / 1000) * Complex.cos (((j.1 + 1 : ℕ) : ℂ) * z)

/-- Real-valued Boxcar-10 left log-density polynomial `R(x)`. -/
noncomputable def boxcarR (x : ℝ) : ℝ :=
  ∑ j : Fin 10, ((boxcarRCoeff j.1 : ℝ) / 1000) * Real.cos (((j.1 + 1 : ℕ) : ℝ) * x)

/-- Real-valued Boxcar-10 right log-density polynomial `S(x)`. -/
noncomputable def boxcarS (x : ℝ) : ℝ :=
  ∑ j : Fin 10, ((boxcarSCoeff j.1 : ℝ) / 1000) * Real.cos (((j.1 + 1 : ℕ) : ℝ) * x)

/-- Strip-shifted complex Boxcar-10 polynomial `R_beta(z)` at height `β`. -/
noncomputable def boxcarRbetaC (β : ℝ) (z : ℂ) : ℂ :=
  ∑ j : Fin 10, ((boxcarRCoeff j.1 : ℂ) / 1000) *
    (Real.cosh (((j.1 + 1 : ℕ) : ℝ) * β) : ℂ) * Complex.cos (((j.1 + 1 : ℕ) : ℂ) * z)

/-- Strip-shifted complex Boxcar-10 polynomial `S_beta(z)` at height `β`. -/
noncomputable def boxcarSbetaC (β : ℝ) (z : ℂ) : ℂ :=
  ∑ j : Fin 10, ((boxcarSCoeff j.1 : ℂ) / 1000) *
    (Real.cosh (((j.1 + 1 : ℕ) : ℝ) * β) : ℂ) * Complex.cos (((j.1 + 1 : ℕ) : ℂ) * z)

/-- Strip-shifted real Boxcar-10 polynomial `R_beta(x)` at height `β`. -/
noncomputable def boxcarRbeta (β : ℝ) (x : ℝ) : ℝ :=
  ∑ j : Fin 10, ((boxcarRCoeff j.1 : ℝ) / 1000) *
    Real.cosh (((j.1 + 1 : ℕ) : ℝ) * β) * Real.cos (((j.1 + 1 : ℕ) : ℝ) * x)

/-- Strip-shifted real Boxcar-10 polynomial `S_beta(x)` at height `β`. -/
noncomputable def boxcarSbeta (β : ℝ) (x : ℝ) : ℝ :=
  ∑ j : Fin 10, ((boxcarSCoeff j.1 : ℝ) / 1000) *
    Real.cosh (((j.1 + 1 : ℕ) : ℝ) * β) * Real.cos (((j.1 + 1 : ℕ) : ℝ) * x)

/-- Complex-analytic unnormalized Boxcar-10 left filter `F(z) = 2^(R(z))`. -/
noncomputable def boxcarFC (z : ℂ) : ℂ := Complex.exp (boxcarRC z * (Real.log 2 : ℂ))
/-- Complex-analytic unnormalized Boxcar-10 right filter `G(z) = 2^(S(z))`. -/
noncomputable def boxcarGC (z : ℂ) : ℂ := Complex.exp (boxcarSC z * (Real.log 2 : ℂ))
/-- Complex-analytic tilted left filter `F^kappa(z) = 2^(kappa * R(z))`. -/
noncomputable def boxcarFkC (z : ℂ) : ℂ :=
  Complex.exp ((boxcarKappa : ℂ) * boxcarRC z * (Real.log 2 : ℂ))
/-- Complex-analytic tilted right filter `G^kappa(z) = 2^(kappa * S(z))`. -/
noncomputable def boxcarGkC (z : ℂ) : ℂ :=
  Complex.exp ((boxcarKappa : ℂ) * boxcarSC z * (Real.log 2 : ℂ))
/-- Complex strip-envelope left weight `2^(2 * R_beta(z))`. -/
noncomputable def boxcarF2bC (β : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (2 * boxcarRbetaC β z * (Real.log 2 : ℂ))
/-- Complex strip-envelope right weight `2^(2 * S_beta(z))`. -/
noncomputable def boxcarG2bC (β : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (2 * boxcarSbetaC β z * (Real.log 2 : ℂ))

/-- Real unnormalized Boxcar-10 left filter `F(x) = 2^(R(x))`. -/
noncomputable def boxcarF (x : ℝ) : ℝ := (2 : ℝ) ^ (boxcarR x)
/-- Real unnormalized Boxcar-10 right filter `G(x) = 2^(S(x))`. -/
noncomputable def boxcarG (x : ℝ) : ℝ := (2 : ℝ) ^ (boxcarS x)
/-- Real tilted Boxcar-10 left filter `F^kappa(x) = 2^(kappa * R(x))`. -/
noncomputable def boxcarFk (x : ℝ) : ℝ := (2 : ℝ) ^ (boxcarKappa * boxcarR x)
/-- Real tilted Boxcar-10 right filter `G^kappa(x) = 2^(kappa * S(x))`. -/
noncomputable def boxcarGk (x : ℝ) : ℝ := (2 : ℝ) ^ (boxcarKappa * boxcarS x)
/-- Real strip-envelope left weight `2^(2 * R_beta(x))`. -/
noncomputable def boxcarF2b (β : ℝ) (x : ℝ) : ℝ := (2 : ℝ) ^ (2 * boxcarRbeta β x)
/-- Real strip-envelope right weight `2^(2 * S_beta(x))`. -/
noncomputable def boxcarG2b (β : ℝ) (x : ℝ) : ℝ := (2 : ℝ) ^ (2 * boxcarSbeta β x)

/-- Continuous circle normalization `Z_f = circleAvgReal boxcarF`. -/
noncomputable def boxcarZf : ℝ := circleAvgReal boxcarF
/-- Continuous circle normalization `Z_g = circleAvgReal boxcarG`. -/
noncomputable def boxcarZg : ℝ := circleAvgReal boxcarG
/-- Continuous circle tilted normalization `Z_{f,kappa} = circleAvgReal boxcarFk`. -/
noncomputable def boxcarZfk : ℝ := circleAvgReal boxcarFk
/-- Continuous circle tilted normalization `Z_{g,kappa} = circleAvgReal boxcarGk`. -/
noncomputable def boxcarZgk : ℝ := circleAvgReal boxcarGk

/-- Complex-analytic normalized Boxcar-10 left density `f(z) = F(z) / Z_f`. -/
noncomputable def boxcarfC (z : ℂ) : ℂ := boxcarFC z / (boxcarZf : ℂ)
/-- Complex-analytic normalized Boxcar-10 right density `g(z) = G(z) / Z_g`. -/
noncomputable def boxcargC (z : ℂ) : ℂ := boxcarGC z / (boxcarZg : ℂ)
/-- Real normalized Boxcar-10 left density `f(x) = F(x) / Z_f`. -/
noncomputable def boxcarf (x : ℝ) : ℝ := boxcarF x / boxcarZf
/-- Real normalized Boxcar-10 right density `g(x) = G(x) / Z_g`. -/
noncomputable def boxcarg (x : ℝ) : ℝ := boxcarG x / boxcarZg

/-- Complex-analytic unnormalized convolution `P(z) = avg_w F(z + w) * G(w)`. -/
noncomputable def boxcarPC (z : ℂ) : ℂ :=
  circleAvg (fun w : ℝ => boxcarFC (z + (w : ℂ)) * boxcarGC (w : ℂ))

/-- Complex-analytic weighted convolution `Y(z) = avg_w F(z + w) * G(w) * (R(z + w) + S(w))`. -/
noncomputable def boxcarYC (z : ℂ) : ℂ :=
  circleAvg (fun w : ℝ =>
    boxcarFC (z + (w : ℂ)) * boxcarGC (w : ℂ) * (boxcarRC (z + (w : ℂ)) + boxcarSC (w : ℂ)))

/-- Complex-analytic normalized convolution `Q(z) = avg_w f(z + w) * g(w)`. -/
noncomputable def boxcarQC (z : ℂ) : ℂ :=
  circleAvg (fun w : ℝ => boxcarfC (z + (w : ℂ)) * boxcargC (w : ℂ))

/-- Real unnormalized convolution `P(x) = avg_w F(x + w) * G(w)`. -/
noncomputable def boxcarP (x : ℝ) : ℝ :=
  circleAvgReal (fun w : ℝ => boxcarF (x + w) * boxcarG w)

/-- Real weighted convolution `Y(x) = avg_w F(x + w) * G(w) * (R(x + w) + S(w))`. -/
noncomputable def boxcarY (x : ℝ) : ℝ :=
  circleAvgReal (fun w : ℝ => boxcarF (x + w) * boxcarG w * (boxcarR (x + w) + boxcarS w))

/-- Real normalized convolution `Q(x) = P(x) / (Z_f * Z_g)`. -/
noncomputable def boxcarQ (x : ℝ) : ℝ := boxcarP x / (boxcarZf * boxcarZg)

/-- Continuous Boxcar-10 tilting normalization constant `H`. -/
noncomputable def boxcarH : ℝ :=
  Real.logb 2 boxcarZfk + Real.logb 2 boxcarZgk -
    boxcarKappa * (Real.logb 2 boxcarZf + Real.logb 2 boxcarZg)

/-- Continuous log-convolution `L(x) = log_2 Q(x)`. -/
noncomputable def boxcarL (x : ℝ) : ℝ :=
  Real.logb 2 (boxcarP x) - (Real.logb 2 boxcarZf + Real.logb 2 boxcarZg)

/-- Continuous conditional expectation `B(x) = Y(x) / P(x) - log_2(Z_f * Z_g)`. -/
noncomputable def boxcarB (x : ℝ) : ℝ :=
  boxcarY x / boxcarP x - (Real.logb 2 boxcarZf + Real.logb 2 boxcarZg)

/-- Continuous Boxcar-10 filtering gain `U(x) = L(x) + (kappa - 1) * B(x) - H`. -/
noncomputable def boxcarU (x : ℝ) : ℝ :=
  boxcarL x + (boxcarKappa - 1) * boxcarB x - boxcarH

/-- Continuous Boxcar-10 filtering cost `V(x) = (2 - kappa) * B(x) - 2 * L(x) + H`. -/
noncomputable def boxcarV (x : ℝ) : ℝ :=
  (2 - boxcarKappa) * boxcarB x - 2 * boxcarL x + boxcarH

/-- Complex-analytic continuation of `L(z) = log(Q(z)) / log 2`. -/
noncomputable def boxcarLC (z : ℂ) : ℂ :=
  Complex.log (boxcarQC z) / (Real.log 2 : ℂ)

/-- Complex-analytic continuation of `B(z)`. -/
noncomputable def boxcarBC (z : ℂ) : ℂ :=
  circleAvg (fun w : ℝ =>
    boxcarfC (z + (w : ℂ)) * boxcargC (w : ℂ) *
      (boxcarRC (z + (w : ℂ)) + boxcarSC (w : ℂ) -
        ((Real.logb 2 boxcarZf + Real.logb 2 boxcarZg : ℝ) : ℂ))) / boxcarQC z

/-- Complex-analytic continuation of `U(z)`. -/
noncomputable def boxcarUC (z : ℂ) : ℂ :=
  boxcarLC z + ((boxcarKappa - 1 : ℝ) : ℂ) * boxcarBC z - (boxcarH : ℂ)

/-- Complex-analytic continuation of `V(z)`. -/
noncomputable def boxcarVC (z : ℂ) : ℂ :=
  ((2 - boxcarKappa : ℝ) : ℂ) * boxcarBC z - 2 * boxcarLC z + (boxcarH : ℂ)

/-! #### Elementary Properties (Real Restriction, Entirety, Periodicity, Even Symmetry) -/

private lemma cos_mul_add_two_pi (m : ℕ) (z : ℂ) :
    Complex.cos ((m : ℂ) * (z + (2 * Real.pi : ℝ))) = Complex.cos ((m : ℂ) * z) := by
  have h : (m : ℂ) * (z + (2 * Real.pi : ℝ)) = (m : ℂ) * z + ((m : ℤ) : ℂ) * (2 * Real.pi) := by
    push_cast; ring
  rw [h, Complex.cos_add_int_mul_two_pi]

lemma real_two_rpow_eq_cexp (x : ℝ) :
    Complex.exp ((x : ℂ) * (Real.log 2 : ℂ)) = (((2 : ℝ) ^ x : ℝ) : ℂ) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm (Real.log 2) x,
    ← Complex.ofReal_mul]
  exact (Complex.ofReal_exp (x * Real.log 2)).symm

lemma boxcarR_C_ofReal (x : ℝ) : boxcarRC (x : ℂ) = (boxcarR x : ℂ) := by
  unfold boxcarRC boxcarR
  push_cast
  rfl

lemma boxcarS_C_ofReal (x : ℝ) : boxcarSC (x : ℂ) = (boxcarS x : ℂ) := by
  unfold boxcarSC boxcarS
  push_cast
  rfl

lemma boxcarRbeta_C_ofReal (β x : ℝ) : boxcarRbetaC β (x : ℂ) = (boxcarRbeta β x : ℂ) := by
  unfold boxcarRbetaC boxcarRbeta
  push_cast
  rfl

lemma boxcarSbeta_C_ofReal (β x : ℝ) : boxcarSbetaC β (x : ℂ) = (boxcarSbeta β x : ℂ) := by
  unfold boxcarSbetaC boxcarSbeta
  push_cast
  rfl

lemma boxcarF_C_ofReal (x : ℝ) : boxcarFC (x : ℂ) = (boxcarF x : ℂ) := by
  unfold boxcarFC boxcarF; rw [boxcarR_C_ofReal, real_two_rpow_eq_cexp]

lemma boxcarG_C_ofReal (x : ℝ) : boxcarGC (x : ℂ) = (boxcarG x : ℂ) := by
  unfold boxcarGC boxcarG; rw [boxcarS_C_ofReal, real_two_rpow_eq_cexp]

lemma boxcarFk_C_ofReal (x : ℝ) : boxcarFkC (x : ℂ) = (boxcarFk x : ℂ) := by
  unfold boxcarFkC boxcarFk
  rw [boxcarR_C_ofReal, ← Complex.ofReal_mul, real_two_rpow_eq_cexp]

lemma boxcarGk_C_ofReal (x : ℝ) : boxcarGkC (x : ℂ) = (boxcarGk x : ℂ) := by
  unfold boxcarGkC boxcarGk
  rw [boxcarS_C_ofReal, ← Complex.ofReal_mul, real_two_rpow_eq_cexp]

lemma boxcarF2b_C_ofReal (β x : ℝ) : boxcarF2bC β (x : ℂ) = (boxcarF2b β x : ℂ) := by
  unfold boxcarF2bC boxcarF2b
  rw [boxcarRbeta_C_ofReal]
  have h : (2 : ℂ) * (boxcarRbeta β x : ℂ) = ((2 * boxcarRbeta β x : ℝ) : ℂ) := by push_cast; rfl
  rw [h, real_two_rpow_eq_cexp]

lemma boxcarG2b_C_ofReal (β x : ℝ) : boxcarG2bC β (x : ℂ) = (boxcarG2b β x : ℂ) := by
  unfold boxcarG2bC boxcarG2b
  rw [boxcarSbeta_C_ofReal]
  have h : (2 : ℂ) * (boxcarSbeta β x : ℂ) = ((2 * boxcarSbeta β x : ℝ) : ℂ) := by push_cast; rfl
  rw [h, real_two_rpow_eq_cexp]

lemma boxcarf_C_ofReal (x : ℝ) : boxcarfC (x : ℂ) = (boxcarf x : ℂ) := by
  unfold boxcarfC boxcarf; rw [boxcarF_C_ofReal]; push_cast; rfl

lemma boxcarg_C_ofReal (x : ℝ) : boxcargC (x : ℂ) = (boxcarg x : ℂ) := by
  unfold boxcargC boxcarg; rw [boxcarG_C_ofReal]; push_cast; rfl

lemma boxcarP_C_ofReal (x : ℝ) : boxcarPC (x : ℂ) = (boxcarP x : ℂ) := by
  unfold boxcarPC boxcarP
  have hfun : (fun w : ℝ => boxcarFC ((x : ℂ) + (w : ℂ)) * boxcarGC (w : ℂ)) =
      fun w : ℝ => ((boxcarF (x + w) * boxcarG w : ℝ) : ℂ) := by
    funext w
    rw [← Complex.ofReal_add, boxcarF_C_ofReal, boxcarG_C_ofReal, Complex.ofReal_mul]
  rw [hfun, circleAvg_ofReal]

lemma boxcarY_C_ofReal (x : ℝ) : boxcarYC (x : ℂ) = (boxcarY x : ℂ) := by
  unfold boxcarYC boxcarY
  have hfun : (fun w : ℝ => boxcarFC ((x : ℂ) + (w : ℂ)) * boxcarGC (w : ℂ) *
        (boxcarRC ((x : ℂ) + (w : ℂ)) + boxcarSC (w : ℂ))) =
      fun w : ℝ => ((boxcarF (x + w) * boxcarG w * (boxcarR (x + w) + boxcarS w) : ℝ) : ℂ) := by
    funext w
    rw [← Complex.ofReal_add, boxcarF_C_ofReal, boxcarG_C_ofReal, boxcarR_C_ofReal,
      boxcarS_C_ofReal]
    push_cast; rfl
  rw [hfun, circleAvg_ofReal]

lemma boxcarR_C_per (z : ℂ) : boxcarRC (z + (2 * Real.pi : ℝ)) = boxcarRC z := by
  unfold boxcarRC; refine Finset.sum_congr rfl fun j _ => by rw [cos_mul_add_two_pi]

lemma boxcarS_C_per (z : ℂ) : boxcarSC (z + (2 * Real.pi : ℝ)) = boxcarSC z := by
  unfold boxcarSC; refine Finset.sum_congr rfl fun j _ => by rw [cos_mul_add_two_pi]

lemma boxcarRbeta_C_per (β : ℝ) (z : ℂ) :
    boxcarRbetaC β (z + (2 * Real.pi : ℝ)) = boxcarRbetaC β z := by
  unfold boxcarRbetaC; refine Finset.sum_congr rfl fun j _ => by rw [cos_mul_add_two_pi]

lemma boxcarSbeta_C_per (β : ℝ) (z : ℂ) :
    boxcarSbetaC β (z + (2 * Real.pi : ℝ)) = boxcarSbetaC β z := by
  unfold boxcarSbetaC; refine Finset.sum_congr rfl fun j _ => by rw [cos_mul_add_two_pi]

lemma boxcarF_C_per (z : ℂ) : boxcarFC (z + (2 * Real.pi : ℝ)) = boxcarFC z := by
  unfold boxcarFC; rw [boxcarR_C_per]

lemma boxcarG_C_per (z : ℂ) : boxcarGC (z + (2 * Real.pi : ℝ)) = boxcarGC z := by
  unfold boxcarGC; rw [boxcarS_C_per]

lemma boxcarFk_C_per (z : ℂ) : boxcarFkC (z + (2 * Real.pi : ℝ)) = boxcarFkC z := by
  unfold boxcarFkC; rw [boxcarR_C_per]

lemma boxcarGk_C_per (z : ℂ) : boxcarGkC (z + (2 * Real.pi : ℝ)) = boxcarGkC z := by
  unfold boxcarGkC; rw [boxcarS_C_per]

lemma boxcarF2b_C_per (β : ℝ) (z : ℂ) :
    boxcarF2bC β (z + (2 * Real.pi : ℝ)) = boxcarF2bC β z := by
  unfold boxcarF2bC; rw [boxcarRbeta_C_per]

lemma boxcarG2b_C_per (β : ℝ) (z : ℂ) :
    boxcarG2bC β (z + (2 * Real.pi : ℝ)) = boxcarG2bC β z := by
  unfold boxcarG2bC; rw [boxcarSbeta_C_per]

lemma boxcarf_C_per (z : ℂ) : boxcarfC (z + (2 * Real.pi : ℝ)) = boxcarfC z := by
  unfold boxcarfC; rw [boxcarF_C_per]

lemma boxcarg_C_per (z : ℂ) : boxcargC (z + (2 * Real.pi : ℝ)) = boxcargC z := by
  unfold boxcargC; rw [boxcarG_C_per]

lemma boxcarQ_C_per (z : ℂ) : boxcarQC (z + (2 * Real.pi : ℝ)) = boxcarQC z := by
  unfold boxcarQC
  congr 1; funext w
  rw [show z + (2 * Real.pi : ℝ) + (w : ℂ) = (z + (w : ℂ)) + (2 * Real.pi : ℝ) by ring,
    boxcarf_C_per]

lemma boxcarR_C_diff : Differentiable ℂ boxcarRC := by
  unfold boxcarRC
  refine Differentiable.fun_sum fun j _ => ?_
  exact (differentiable_const _).mul (Complex.differentiable_cos.comp
    ((differentiable_const _).mul differentiable_id))

lemma boxcarS_C_diff : Differentiable ℂ boxcarSC := by
  unfold boxcarSC
  refine Differentiable.fun_sum fun j _ => ?_
  exact (differentiable_const _).mul (Complex.differentiable_cos.comp
    ((differentiable_const _).mul differentiable_id))

lemma boxcarRbeta_C_diff (β : ℝ) : Differentiable ℂ (boxcarRbetaC β) := by
  unfold boxcarRbetaC
  refine Differentiable.fun_sum fun j _ => ?_
  exact (differentiable_const _).mul (Complex.differentiable_cos.comp
    ((differentiable_const _).mul differentiable_id))

lemma boxcarSbeta_C_diff (β : ℝ) : Differentiable ℂ (boxcarSbetaC β) := by
  unfold boxcarSbetaC
  refine Differentiable.fun_sum fun j _ => ?_
  exact (differentiable_const _).mul (Complex.differentiable_cos.comp
    ((differentiable_const _).mul differentiable_id))

lemma boxcarF_C_diff : Differentiable ℂ boxcarFC :=
  Complex.differentiable_exp.comp (boxcarR_C_diff.mul_const _)

lemma boxcarG_C_diff : Differentiable ℂ boxcarGC :=
  Complex.differentiable_exp.comp (boxcarS_C_diff.mul_const _)

lemma boxcarFk_C_diff : Differentiable ℂ boxcarFkC :=
  Complex.differentiable_exp.comp (((differentiable_const _).mul boxcarR_C_diff).mul_const _)

lemma boxcarGk_C_diff : Differentiable ℂ boxcarGkC :=
  Complex.differentiable_exp.comp (((differentiable_const _).mul boxcarS_C_diff).mul_const _)

lemma boxcarF2b_C_diff (β : ℝ) : Differentiable ℂ (boxcarF2bC β) :=
  Complex.differentiable_exp.comp (((differentiable_const _).mul
    (boxcarRbeta_C_diff β)).mul_const _)

lemma boxcarG2b_C_diff (β : ℝ) : Differentiable ℂ (boxcarG2bC β) :=
  Complex.differentiable_exp.comp (((differentiable_const _).mul
    (boxcarSbeta_C_diff β)).mul_const _)

lemma boxcarf_C_diff : Differentiable ℂ boxcarfC := boxcarF_C_diff.div_const _
lemma boxcarg_C_diff : Differentiable ℂ boxcargC := boxcarG_C_diff.div_const _

lemma boxcarQ_C_diff : Differentiable ℂ boxcarQC := by
  unfold boxcarQC
  refine differentiable_circleAvg_param (F' := fun z w =>
    deriv boxcarfC (z + (w : ℂ)) * boxcargC (w : ℂ))
    ?_ ?_ ?_
  · exact (boxcarf_C_diff.continuous.comp (continuous_fst.add
    (Complex.continuous_ofReal.comp continuous_snd))).mul
      (boxcarg_C_diff.continuous.comp (Complex.continuous_ofReal.comp continuous_snd))
  · have hdcont : Continuous (deriv boxcarfC) :=
      (boxcarf_C_diff.contDiff (n := (2 : ℕ))).continuous_deriv (by norm_num)
    exact (hdcont.comp (continuous_fst.add (Complex.continuous_ofReal.comp continuous_snd))).mul
      (boxcarg_C_diff.continuous.comp (Complex.continuous_ofReal.comp continuous_snd))
  · intro z w
    have h1 : HasDerivAt (fun ζ : ℂ => boxcarfC (ζ + (w : ℂ))) (deriv boxcarfC (z + (w : ℂ))) z :=
      by
      have hcomp := (boxcarf_C_diff (z + (w : ℂ))).hasDerivAt.comp z
        ((hasDerivAt_id z).add_const (w : ℂ))
      simpa [Function.comp_def] using hcomp
    exact h1.mul_const (boxcargC (w : ℂ))

lemma boxcarQB_num_diff (C₀ : ℝ) :
    Differentiable ℂ (fun z => circleAvg (fun w : ℝ =>
      boxcarfC (z + (w : ℂ)) * boxcargC (w : ℂ) *
        (boxcarRC (z + (w : ℂ)) + boxcarSC (w : ℂ) - (C₀ : ℂ)))) := by
  set F : ℂ → ℝ → ℂ := fun z w =>
    boxcarfC (z + (w : ℂ)) * boxcargC (w : ℂ) *
      (boxcarRC (z + (w : ℂ)) + boxcarSC (w : ℂ) - (C₀ : ℂ))
  set F' : ℂ → ℝ → ℂ := fun z w =>
    (deriv boxcarfC (z + (w : ℂ)) * (boxcarRC (z + (w : ℂ)) + boxcarSC (w : ℂ) - (C₀ : ℂ)) +
     boxcarfC (z + (w : ℂ)) * deriv boxcarRC (z + (w : ℂ))) * boxcargC (w : ℂ)
  refine differentiable_circleAvg_param (F := F) (F' := F') ?_ ?_ ?_
  · have hadd : Continuous (fun p : ℂ × ℝ => p.1 + (p.2 : ℂ)) :=
      continuous_fst.add (Complex.continuous_ofReal.comp continuous_snd)
    have hsnd : Continuous (fun p : ℂ × ℝ => (p.2 : ℂ)) :=
      Complex.continuous_ofReal.comp continuous_snd
    exact ((boxcarf_C_diff.continuous.comp hadd).mul (boxcarg_C_diff.continuous.comp hsnd)).mul
      (((boxcarR_C_diff.continuous.comp hadd).add (boxcarS_C_diff.continuous.comp hsnd)).sub
        continuous_const)
  · have hadd : Continuous (fun p : ℂ × ℝ => p.1 + (p.2 : ℂ)) :=
      continuous_fst.add (Complex.continuous_ofReal.comp continuous_snd)
    have hsnd : Continuous (fun p : ℂ × ℝ => (p.2 : ℂ)) :=
      Complex.continuous_ofReal.comp continuous_snd
    have hdf : Continuous (deriv boxcarfC) := (boxcarf_C_diff.contDiff (n :=
      (2 : ℕ))).continuous_deriv (by norm_num)
    have hdr : Continuous (deriv boxcarRC) := (boxcarR_C_diff.contDiff (n :=
      (2 : ℕ))).continuous_deriv (by norm_num)
    exact (((hdf.comp hadd).mul (((boxcarR_C_diff.continuous.comp hadd).add
        (boxcarS_C_diff.continuous.comp hsnd)).sub continuous_const)).add
      ((boxcarf_C_diff.continuous.comp hadd).mul (hdr.comp hadd))).mul
      (boxcarg_C_diff.continuous.comp hsnd)
  · intro z w
    have hf : HasDerivAt (fun ζ : ℂ => boxcarfC (ζ + (w : ℂ))) (deriv boxcarfC (z + (w : ℂ))) z :=
      by
      simpa [Function.comp_def] using
        (boxcarf_C_diff (z + (w : ℂ))).hasDerivAt.comp z ((hasDerivAt_id z).add_const (w : ℂ))
    have hr : HasDerivAt (fun ζ : ℂ => boxcarRC (ζ + (w : ℂ)) + boxcarSC (w : ℂ) - (C₀ : ℂ))
        (deriv boxcarRC (z + (w : ℂ))) z := by
      have h1 : HasDerivAt (fun ζ : ℂ => boxcarRC (ζ + (w : ℂ))) (deriv boxcarRC (z +
        (w : ℂ))) z := by
        simpa [Function.comp_def] using
          (boxcarR_C_diff (z + (w : ℂ))).hasDerivAt.comp z ((hasDerivAt_id z).add_const (w : ℂ))
      simpa using (h1.add_const (boxcarSC (w : ℂ))).sub_const (C₀ : ℂ)
    have hmul : HasDerivAt (fun ζ : ℂ =>
        (boxcarfC (ζ + (w : ℂ)) * (boxcarRC (ζ + (w : ℂ)) + boxcarSC (w : ℂ) - (C₀ : ℂ))) *
          boxcargC (w : ℂ)) (F' z w) z := by
      simpa [F'] using (hf.mul hr).mul_const (boxcargC (w : ℂ))
    have hfun : (fun ζ : ℂ => F ζ w) = fun ζ : ℂ =>
        (boxcarfC (ζ + (w : ℂ)) * (boxcarRC (ζ + (w : ℂ)) + boxcarSC (w : ℂ) - (C₀ : ℂ))) *
          boxcargC (w : ℂ) := by
      funext ζ; dsimp only [F]; ring
    rw [hfun]; exact hmul

lemma boxcarR_even (x : ℝ) : boxcarR (-x) = boxcarR x := by
  unfold boxcarR; refine Finset.sum_congr rfl fun j _ => by rw [mul_neg, Real.cos_neg]

lemma boxcarS_even (x : ℝ) : boxcarS (-x) = boxcarS x := by
  unfold boxcarS; refine Finset.sum_congr rfl fun j _ => by rw [mul_neg, Real.cos_neg]

lemma boxcarRbeta_even (β x : ℝ) : boxcarRbeta β (-x) = boxcarRbeta β x := by
  unfold boxcarRbeta; refine Finset.sum_congr rfl fun j _ => by rw [mul_neg, Real.cos_neg]

lemma boxcarSbeta_even (β x : ℝ) : boxcarSbeta β (-x) = boxcarSbeta β x := by
  unfold boxcarSbeta; refine Finset.sum_congr rfl fun j _ => by rw [mul_neg, Real.cos_neg]

lemma boxcarF_even (x : ℝ) : boxcarF (-x) = boxcarF x := by unfold boxcarF; rw [boxcarR_even]
lemma boxcarG_even (x : ℝ) : boxcarG (-x) = boxcarG x := by unfold boxcarG; rw [boxcarS_even]
lemma boxcarFk_even (x : ℝ) : boxcarFk (-x) = boxcarFk x := by unfold boxcarFk; rw [boxcarR_even]
lemma boxcarGk_even (x : ℝ) : boxcarGk (-x) = boxcarGk x := by unfold boxcarGk; rw [boxcarS_even]
lemma boxcarF2b_even (β x : ℝ) : boxcarF2b β (-x) = boxcarF2b β x := by
  unfold boxcarF2b; rw [boxcarRbeta_even]
lemma boxcarG2b_even (β x : ℝ) : boxcarG2b β (-x) = boxcarG2b β x := by
  unfold boxcarG2b; rw [boxcarSbeta_even]

lemma boxcarR_per : Function.Periodic boxcarR (2 * Real.pi) := fun x => by
  have h := boxcarR_C_per (x : ℂ)
  rw [← Complex.ofReal_add, boxcarR_C_ofReal, boxcarR_C_ofReal] at h
  exact Complex.ofReal_injective h

lemma boxcarS_per : Function.Periodic boxcarS (2 * Real.pi) := fun x => by
  have h := boxcarS_C_per (x : ℂ)
  rw [← Complex.ofReal_add, boxcarS_C_ofReal, boxcarS_C_ofReal] at h
  exact Complex.ofReal_injective h

lemma boxcarF_per : Function.Periodic boxcarF (2 * Real.pi) := fun x => by
  unfold boxcarF; rw [boxcarR_per x]

lemma boxcarG_per : Function.Periodic boxcarG (2 * Real.pi) := fun x => by
  unfold boxcarG; rw [boxcarS_per x]

lemma boxcarFk_per : Function.Periodic boxcarFk (2 * Real.pi) := fun x => by
  unfold boxcarFk; rw [boxcarR_per x]

lemma boxcarGk_per : Function.Periodic boxcarGk (2 * Real.pi) := fun x => by
  unfold boxcarGk; rw [boxcarS_per x]

lemma boxcarF2b_per (β : ℝ) : Function.Periodic (boxcarF2b β) (2 * Real.pi) := fun x => by
  have h := boxcarF2b_C_per β (x : ℂ)
  rw [← Complex.ofReal_add, boxcarF2b_C_ofReal, boxcarF2b_C_ofReal] at h
  exact Complex.ofReal_injective h

lemma boxcarG2b_per (β : ℝ) : Function.Periodic (boxcarG2b β) (2 * Real.pi) := fun x => by
  have h := boxcarG2b_C_per β (x : ℂ)
  rw [← Complex.ofReal_add, boxcarG2b_C_ofReal, boxcarG2b_C_ofReal] at h
  exact Complex.ofReal_injective h

private lemma circleAvgReal_neg {h : ℝ → ℝ} (hper : Function.Periodic h (2 * Real.pi)) :
    circleAvgReal (fun w => h (-w)) = circleAvgReal h := by
  unfold circleAvgReal
  congr 1
  have h1 : ∫ w in (0 : ℝ)..(2 * Real.pi), h (-w) = ∫ w in -(2 * Real.pi)..(0 : ℝ), h w := by
    simp [intervalIntegral.integral_comp_neg]
  rw [h1]
  have h2 := hper.intervalIntegral_add_eq (-(2 * Real.pi)) 0
  simp only [neg_add_cancel, zero_add] at h2
  exact h2

lemma boxcarP_even (x : ℝ) : boxcarP (-x) = boxcarP x := by
  unfold boxcarP
  have hper : Function.Periodic (fun w => boxcarF (x + w) * boxcarG w) (2 * Real.pi) := fun w => by
    dsimp only
    rw [show x + (w + 2 * Real.pi) = (x + w) + 2 * Real.pi by ring, boxcarF_per, boxcarG_per]
  rw [← circleAvgReal_neg hper]
  congr 1; funext w
  rw [show -x + w = -(x + (-w)) by ring, boxcarF_even, boxcarG_even]

lemma boxcarY_even (x : ℝ) : boxcarY (-x) = boxcarY x := by
  unfold boxcarY
  have hper : Function.Periodic
      (fun w => boxcarF (x + w) * boxcarG w * (boxcarR (x + w) + boxcarS w)) (2 * Real.pi) :=
        fun w => by
    dsimp only
    rw [show x + (w + 2 * Real.pi) = (x + w) + 2 * Real.pi by ring,
      boxcarF_per, boxcarG_per, boxcarR_per, boxcarS_per]
  rw [← circleAvgReal_neg hper]
  congr 1; funext w
  rw [show -x + w = -(x + (-w)) by ring, boxcarF_even, boxcarG_even, boxcarR_even, boxcarS_even]

lemma boxcarP_per : Function.Periodic boxcarP (2 * Real.pi) := fun x => by
  unfold boxcarP; congr 1; funext w
  rw [show x + 2 * Real.pi + w = (x + w) + 2 * Real.pi by ring, boxcarF_per]

lemma boxcarY_per : Function.Periodic boxcarY (2 * Real.pi) := fun x => by
  unfold boxcarY; congr 1; funext w
  rw [show x + 2 * Real.pi + w = (x + w) + 2 * Real.pi by ring, boxcarF_per, boxcarR_per]

lemma boxcarU_even (x : ℝ) : boxcarU (-x) = boxcarU x := by
  unfold boxcarU boxcarL boxcarB; rw [boxcarP_even, boxcarY_even]

lemma boxcarV_even (x : ℝ) : boxcarV (-x) = boxcarV x := by
  unfold boxcarV boxcarL boxcarB; rw [boxcarP_even, boxcarY_even]

lemma boxcarU_per : Function.Periodic boxcarU (2 * Real.pi) := fun x => by
  unfold boxcarU boxcarL boxcarB; rw [boxcarP_per, boxcarY_per]

lemma boxcarV_per : Function.Periodic boxcarV (2 * Real.pi) := fun x => by
  unfold boxcarV boxcarL boxcarB; rw [boxcarP_per, boxcarY_per]

/-! ### Part 2: Soundness Bridge from `BoxcarTables` / `BoxcarScalars` to Real Numbers -/

/-- Generic soundness of `Fin.foldl n (fun acc i => dAdd acc (f i)) dZero`. -/
lemma dFoldAdd_mem : ∀ {m : ℕ} {f : Fin m → Dyad} {g : Fin m → ℝ},
    (∀ i : Fin m, (f i).Mem (g i)) →
    (Fin.foldl m (fun acc i => dAdd acc (f i)) dZero).Mem (∑ i : Fin m, g i)
  | 0, _, _, _ => by simpa using dZero_mem
  | m + 1, f, g, hf => by
    rw [Fin.foldl_succ_last, Fin.sum_univ_castSucc]
    exact dAdd_mem (dFoldAdd_mem (fun i => hf i.castSucc)) (hf (Fin.last m))

lemma cosQFn_mem (k : Fin 25) :
    (cosQFn k.1).Mem (Real.cos (2 * Real.pi * (k.1 : ℝ) / (NQUAD : ℝ))) := by
  rw [cosQFn_eq k]
  unfold cosQComp
  by_cases h0 : k.1 = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero]
    exact dOne_mem
  · by_cases h24 : k.1 = QQUAD
    · have harg : 2 * Real.pi * (k.1 : ℝ) / (NQUAD : ℝ) = Real.pi / 2 := by
        rw [h24]; norm_num [QQUAD, NQUAD]; ring
      rw [harg, Real.cos_pi_div_two]
      have hne0 : (k.1 == 0) = false := beq_false_of_ne h0
      have heq24 : (k.1 == QQUAD) = true := beq_iff_eq.mpr h24
      simp only [hne0, heq24, Bool.false_eq_true, ↓reduceIte]
      exact dZero_mem
    · have hne0 : (k.1 == 0) = false := beq_false_of_ne h0
      have hne24 : (k.1 == QQUAD) = false := beq_false_of_ne h24
      simp only [hne0, hne24, Bool.false_eq_true, ↓reduceIte]
      have hbd := cosQ_angle_bounds k h0 h24
      have hang : (dDivNat (dScaleInt (2 * (k.1 : ℤ)) dPi) NQUAD).Mem
          (2 * Real.pi * (k.1 : ℝ) / (NQUAD : ℝ)) := by
        have h1 := dDivNat_mem (n := NQUAD) (dScaleInt_mem (2 * (k.1 : ℤ)) dPi_mem) (by decide)
        simpa [mul_assoc, mul_comm, mul_left_comm] using h1
      exact dCosQuarter_mem hang hbd.1 hbd.2

lemma cosNodeFn_mem (idx : ℕ) :
    (cosNodeFn idx).Mem (Real.cos (2 * Real.pi * (idx : ℝ) / (NQUAD : ℝ))) := by
  set m := idx % NQUAD
  have hdiv : idx = NQUAD * (idx / NQUAD) + m := (Nat.div_add_mod idx NQUAD).symm
  have hcos_eq : Real.cos (2 * Real.pi * (idx : ℝ) / (NQUAD : ℝ)) =
      Real.cos (2 * Real.pi * (m : ℝ) / (NQUAD : ℝ)) := by
    have harg : 2 * Real.pi * (idx : ℝ) / (NQUAD : ℝ) =
        2 * Real.pi * (m : ℝ) / (NQUAD : ℝ) + ((idx / NQUAD : ℕ) : ℤ) * (2 * Real.pi) := by
      have hR : (idx : ℝ) = (NQUAD : ℝ) * ((idx / NQUAD : ℕ) : ℝ) + (m : ℝ) := by
        exact_mod_cast hdiv
      rw [hR, Int.cast_natCast]; norm_num [NQUAD]; ring
    rw [harg, Real.cos_add_int_mul_two_pi]
  rw [hcos_eq]
  unfold cosNodeFn
  change (if m ≤ QQUAD then cosQFn m
    else if m ≤ HQUAD then dNeg (cosQFn (HQUAD - m))
    else if m ≤ HQUAD + QQUAD then dNeg (cosQFn (m - HQUAD))
    else cosQFn (NQUAD - m)).Mem (Real.cos (2 * Real.pi * (m : ℝ) / (NQUAD : ℝ)))
  have hm_lt : m < NQUAD := Nat.mod_lt idx (by decide)
  have hQ_eq : QQUAD = 24 := rfl
  have hH_eq : HQUAD = 48 := rfl
  have hN_eq : NQUAD = 96 := rfl
  split_ifs with h1 h2 h3
  · exact cosQFn_mem ⟨m, by omega⟩
  · have heq : Real.cos (2 * Real.pi * (m : ℝ) / (NQUAD : ℝ)) =
        -Real.cos (2 * Real.pi * ((HQUAD - m : ℕ) : ℝ) / (NQUAD : ℝ)) := by
      have hsub : 2 * Real.pi * (m : ℝ) / (NQUAD : ℝ) =
          Real.pi - 2 * Real.pi * ((HQUAD - m : ℕ) : ℝ) / (NQUAD : ℝ) := by
        rw [Nat.cast_sub h2]; norm_num [HQUAD, NQUAD]; ring
      rw [hsub, Real.cos_pi_sub]
    rw [heq]
    exact dNeg_mem (cosQFn_mem ⟨HQUAD - m, by omega⟩)
  · have heq : Real.cos (2 * Real.pi * (m : ℝ) / (NQUAD : ℝ)) =
        -Real.cos (2 * Real.pi * ((m - HQUAD : ℕ) : ℝ) / (NQUAD : ℝ)) := by
      have hsub : 2 * Real.pi * (m : ℝ) / (NQUAD : ℝ) =
          2 * Real.pi * ((m - HQUAD : ℕ) : ℝ) / (NQUAD : ℝ) + Real.pi := by
        rw [Nat.cast_sub (by omega : HQUAD ≤ m)]; norm_num [HQUAD, NQUAD]; ring
      rw [hsub, Real.cos_add_pi]
    rw [heq]
    exact dNeg_mem (cosQFn_mem ⟨m - HQUAD, by omega⟩)
  · have heq : Real.cos (2 * Real.pi * (m : ℝ) / (NQUAD : ℝ)) =
        Real.cos (2 * Real.pi * ((NQUAD - m : ℕ) : ℝ) / (NQUAD : ℝ)) := by
      have hsub : 2 * Real.pi * (m : ℝ) / (NQUAD : ℝ) =
          2 * Real.pi - 2 * Real.pi * ((NQUAD - m : ℕ) : ℝ) / (NQUAD : ℝ) := by
        rw [Nat.cast_sub hm_lt.le]; norm_num [NQUAD]; ring
      rw [hsub, Real.cos_two_pi_sub]
    rw [heq]
    exact cosQFn_mem ⟨NQUAD - m, by omega⟩

lemma coshJbFn_mem (j : Fin 10) :
    (coshJbFn j.1).Mem (Real.cosh (((j.1 + 1 : ℕ) : ℝ) * (14 / 100 : ℝ))) := by
  rw [coshJbFn_eq j]
  unfold coshJbComp
  have hrat : (dOfRat (14 * ((j.1 + 1 : ℕ) : ℤ)) 100).Mem (((j.1 + 1 : ℕ) : ℝ) * (14 / 100 : ℝ)) :=
    by
    have h := dOfRat_mem (p := 14 * ((j.1 + 1 : ℕ) : ℤ)) (q := 100) (by norm_num)
    convert h using 1; push_cast; ring
  have hbd := coshJb_exp_bounds j
  exact dCosh_mem hrat hbd.1 hbd.2

lemma coshJsFn_mem (j : Fin 10) :
    (coshJsFn j.1).Mem (Real.cosh (((j.1 + 1 : ℕ) : ℝ) * (35 / 100 : ℝ))) := by
  rw [coshJsFn_eq j]
  unfold coshJsComp
  have hrat : (dOfRat (35 * ((j.1 + 1 : ℕ) : ℤ)) 100).Mem (((j.1 + 1 : ℕ) : ℝ) * (35 / 100 : ℝ)) :=
    by
    have h := dOfRat_mem (p := 35 * ((j.1 + 1 : ℕ) : ℤ)) (q := 100) (by norm_num)
    convert h using 1; push_cast; ring
  have hbd := coshJs_exp_bounds j
  exact dCosh_mem hrat hbd.1 hbd.2

/-- Quadrature node `x_i = 2 * pi * i / 96`. -/
noncomputable def quadNode (i : ℕ) : ℝ := 2 * Real.pi * (i : ℝ) / (NQUAD : ℝ)

lemma symIdx_lt (i : ℕ) : symIdx i < 49 := by
  unfold symIdx; dsimp only
  have hH_eq : HQUAD = 48 := rfl
  have hN_eq : NQUAD = 96 := rfl
  have := Nat.mod_lt i (by decide : 0 < NQUAD)
  split_ifs <;> omega

lemma even_periodic_symIdx {φ : ℝ → ℝ} (heven : ∀ x, φ (-x) = φ x)
    (hper : Function.Periodic φ (2 * Real.pi)) (i : ℕ) :
    φ (quadNode (symIdx i)) = φ (quadNode i) := by
  set m := i % NQUAD
  have hdiv : i = NQUAD * (i / NQUAD) + m := (Nat.div_add_mod i NQUAD).symm
  have hmod : φ (quadNode i) = φ (quadNode m) := by
    have harg : quadNode i = quadNode m + ((i / NQUAD : ℕ) : ℝ) * (2 * Real.pi) := by
      unfold quadNode
      have hR : (i : ℝ) = (NQUAD : ℝ) * ((i / NQUAD : ℕ) : ℝ) + (m : ℝ) := by exact_mod_cast hdiv
      rw [hR]; norm_num [NQUAD]; ring
    rw [harg]
    simpa [nsmul_eq_mul] using hper.nat_mul (i / NQUAD) (quadNode m)
  rw [hmod]
  unfold symIdx
  change φ (quadNode (if m ≤ HQUAD then m else NQUAD - m)) = φ (quadNode m)
  split_ifs with hm
  · rfl
  · have hlt : m < NQUAD := Nat.mod_lt i (by decide)
    have harg : quadNode (NQUAD - m) = -quadNode m + 2 * Real.pi := by
      unfold quadNode; rw [Nat.cast_sub hlt.le]; norm_num [NQUAD]; ring
    rw [harg, hper, heven]

lemma rNodeFn_mem (i : Fin 49) : (rNodeFn i.1).Mem (boxcarR (quadNode i.1)) := by
  rw [rNodeFn_eq i]; unfold rNodeComp boxcarR
  have hsum : boxcarR (quadNode i.1) =
      (∑ j : Fin 10, (boxcarRCoeff j.1 : ℝ) * Real.cos (2 * Real.pi * ((i.1 * (j.1 +
        1) : ℕ) : ℝ) / (NQUAD : ℝ))) /
      ((1000 : ℕ) : ℝ) := by
    unfold boxcarR quadNode
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast; rw [div_mul_eq_mul_div]; congr 3; ring
  unfold boxcarR at hsum
  rw [hsum]
  refine dDivNat_mem (n := 1000) (dFoldAdd_mem fun j => ?_) (by norm_num)
  exact dScaleInt_mem (boxcarRCoeff j.1) (cosNodeFn_mem (i.1 * (j.1 + 1)))

lemma sNodeFn_mem (i : Fin 49) : (sNodeFn i.1).Mem (boxcarS (quadNode i.1)) := by
  rw [sNodeFn_eq i]; unfold sNodeComp
  have hsum : boxcarS (quadNode i.1) =
      (∑ j : Fin 10, (boxcarSCoeff j.1 : ℝ) * Real.cos (2 * Real.pi * ((i.1 * (j.1 +
        1) : ℕ) : ℝ) / (NQUAD : ℝ))) /
      ((1000 : ℕ) : ℝ) := by
    unfold boxcarS quadNode
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast; rw [div_mul_eq_mul_div]; congr 3; ring
  rw [hsum]
  refine dDivNat_mem (n := 1000) (dFoldAdd_mem fun j => ?_) (by norm_num)
  exact dScaleInt_mem (boxcarSCoeff j.1) (cosNodeFn_mem (i.1 * (j.1 + 1)))

lemma rbNodeFn_mem (i : Fin 49) : (rbNodeFn i.1).Mem (boxcarRbeta (14 / 100) (quadNode i.1)) := by
  rw [rbNodeFn_eq i]; unfold rbNodeComp
  have hsum : boxcarRbeta (14 / 100) (quadNode i.1) =
      (∑ j : Fin 10, (boxcarRCoeff j.1 : ℝ) *
        (Real.cosh (((j.1 + 1 : ℕ) : ℝ) * (14 / 100 : ℝ)) *
          Real.cos (2 * Real.pi * ((i.1 * (j.1 + 1) : ℕ) : ℝ) / (NQUAD : ℝ)))) / ((1000 : ℕ) : ℝ) :=
            by
    unfold boxcarRbeta quadNode
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_assoc]; congr 4; ring
  rw [hsum]
  refine dDivNat_mem (n := 1000) (dFoldAdd_mem fun j => ?_) (by norm_num)
  exact dScaleInt_mem (boxcarRCoeff j.1) (dMul_mem (coshJbFn_mem j) (cosNodeFn_mem (i.1 * (j.1 +
    1))))

lemma sbNodeFn_mem (i : Fin 49) : (sbNodeFn i.1).Mem (boxcarSbeta (14 / 100) (quadNode i.1)) := by
  rw [sbNodeFn_eq i]; unfold sbNodeComp
  have hsum : boxcarSbeta (14 / 100) (quadNode i.1) =
      (∑ j : Fin 10, (boxcarSCoeff j.1 : ℝ) *
        (Real.cosh (((j.1 + 1 : ℕ) : ℝ) * (14 / 100 : ℝ)) *
          Real.cos (2 * Real.pi * ((i.1 * (j.1 + 1) : ℕ) : ℝ) / (NQUAD : ℝ)))) / ((1000 : ℕ) : ℝ) :=
            by
    unfold boxcarSbeta quadNode
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_assoc]; congr 4; ring
  rw [hsum]
  refine dDivNat_mem (n := 1000) (dFoldAdd_mem fun j => ?_) (by norm_num)
  exact dScaleInt_mem (boxcarSCoeff j.1) (dMul_mem (coshJbFn_mem j) (cosNodeFn_mem (i.1 * (j.1 +
    1))))

lemma dKappa_mem : dKappa.Mem boxcarKappa := by
  simpa [dKappa, boxcarKappa] using dOfRat_mem (p := 1034) (q := 1000) (by norm_num)

lemma fNodeFn_mem (i : Fin 49) : (fNodeFn i.1).Mem (boxcarF (quadNode i.1)) := by
  have hb := nodeExp_side_bounds i
  rw [fNodeFn_eq i]; exact dPow2_mem (rNodeFn_mem i) hb.1 hb.2.1

lemma gNodeFn_mem (i : Fin 49) : (gNodeFn i.1).Mem (boxcarG (quadNode i.1)) := by
  have hb := nodeExp_side_bounds i
  rw [gNodeFn_eq i]; exact dPow2_mem (sNodeFn_mem i) hb.2.2.1 hb.2.2.2.1

lemma fkNodeFn_mem (i : Fin 49) : (fkNodeFn i.1).Mem (boxcarFk (quadNode i.1)) := by
  have hb := nodeExp_side_bounds i
  rw [fkNodeFn_eq i]
  exact dPow2_mem (dMul_mem dKappa_mem (rNodeFn_mem i)) hb.2.2.2.2.1 hb.2.2.2.2.2.1

lemma gkNodeFn_mem (i : Fin 49) : (gkNodeFn i.1).Mem (boxcarGk (quadNode i.1)) := by
  have hb := nodeExp_side_bounds i
  rw [gkNodeFn_eq i]
  exact dPow2_mem (dMul_mem dKappa_mem (sNodeFn_mem i)) hb.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.1

lemma f2bNodeFn_mem (i : Fin 49) : (f2bNodeFn i.1).Mem (boxcarF2b (14 / 100) (quadNode i.1)) := by
  have hb := nodeExp_side_bounds i
  rw [f2bNodeFn_eq i]
  exact dPow2_mem (by simpa using dScaleInt_mem 2 (rbNodeFn_mem i))
    hb.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2.1

lemma g2bNodeFn_mem (i : Fin 49) : (g2bNodeFn i.1).Mem (boxcarG2b (14 / 100) (quadNode i.1)) := by
  have hb := nodeExp_side_bounds i
  rw [g2bNodeFn_eq i]
  exact dPow2_mem (by simpa using dScaleInt_mem 2 (sbNodeFn_mem i))
    hb.2.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2.2.2

/-- Even-symmetry trapezoid rule reduction on `N = 96` nodes. -/
lemma trapSumReal_96_even {φ : ℝ → ℝ} (heven : ∀ x, φ (-x) = φ x)
    (hper : Function.Periodic φ (2 * Real.pi)) :
    trapSumReal NQUAD φ =
    (∑ i : Fin 49, (symWgt i.1 : ℝ) * φ (quadNode i.1)) / (NQUAD : ℝ) := by
  unfold trapSumReal
  rw [inv_mul_eq_div]
  congr 1
  -- Split `Fin 96` into `{0}`, `1..47`, `{48}`, `49..95` and fold via `even_periodic_symIdx`:
  have h1 : ∑ i : Fin NQUAD, φ (2 * Real.pi * (i.1 : ℝ) / (NQUAD : ℝ)) =
      ∑ i : Fin NQUAD, φ (quadNode (symIdx i.1)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (even_periodic_symIdx heven hper i.1).symm
  rw [h1]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun i : Fin NQUAD =>
    (⟨symIdx i.1, symIdx_lt i.1⟩ : Fin 49))
    (t := (Finset.univ : Finset (Fin 49))) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hval : ∀ i ∈ Finset.univ.filter (fun i : Fin NQUAD => (⟨symIdx i.1, symIdx_lt i.1⟩ : Fin
    49) = j),
      φ (quadNode (symIdx i.1)) = φ (quadNode j.1) := fun i hi => by
    have heq := (Finset.mem_filter.mp hi).2
    have hval' : symIdx i.1 = j.1 := congrArg Fin.val heq
    rw [hval']
  rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hcard : ∀ k : Fin 49, ((Finset.univ.filter (fun i : Fin NQUAD =>
      (⟨symIdx i.1, symIdx_lt i.1⟩ : Fin 49) = k)).card : ℤ) = symWgt k.1 := by decide
  exact_mod_cast hcard j

lemma avgSymFn_mem {f : ℕ → Dyad} {φ : ℝ → ℝ}
    (heven : ∀ x, φ (-x) = φ x) (hper : Function.Periodic φ (2 * Real.pi))
    (hf : ∀ i : Fin 49, (f i.1).Mem (φ (quadNode i.1))) :
    (avgSymFn f).Mem (trapSumReal NQUAD φ) := by
  rw [trapSumReal_96_even heven hper]
  unfold avgSymFn
  refine dDivNat_mem (n := NQUAD) (dFoldAdd_mem fun i => ?_) (by decide)
  exact dScaleInt_mem (symWgt i.1) (hf i)

lemma dZfHat_mem : dZfHat.Mem (trapSumReal NQUAD boxcarF) :=
  avgSymFn_mem boxcarF_even boxcarF_per fNodeFn_mem

lemma dZgHat_mem : dZgHat.Mem (trapSumReal NQUAD boxcarG) :=
  avgSymFn_mem boxcarG_even boxcarG_per gNodeFn_mem

lemma dZfkHat_mem : dZfkHat.Mem (trapSumReal NQUAD boxcarFk) :=
  avgSymFn_mem boxcarFk_even boxcarFk_per fkNodeFn_mem

lemma dZgkHat_mem : dZgkHat.Mem (trapSumReal NQUAD boxcarGk) :=
  avgSymFn_mem boxcarGk_even boxcarGk_per gkNodeFn_mem

lemma dT2rb_mem : dT2rb.Mem (trapSumReal NQUAD (boxcarF2b (14 / 100))) :=
  avgSymFn_mem (boxcarF2b_even _) (boxcarF2b_per _) f2bNodeFn_mem

lemma dT2sb_mem : dT2sb.Mem (trapSumReal NQUAD (boxcarG2b (14 / 100))) :=
  avgSymFn_mem (boxcarG2b_even _) (boxcarG2b_per _) g2bNodeFn_mem

/-- Discrete 96-node convolution approximation `P_hat(j)`. -/
noncomputable def pHatR (j : ℕ) : ℝ :=
  trapSumReal NQUAD (fun w => boxcarF (quadNode j + w) * boxcarG w)

/-- Discrete 96-node weighted convolution approximation `Y_hat(j)`. -/
noncomputable def yHatR (j : ℕ) : ℝ :=
  trapSumReal NQUAD (fun w => boxcarF (quadNode j + w) * boxcarG w * (boxcarR (quadNode j + w) +
    boxcarS w))

/-- Discrete 96-node tilting constant approximation `H_hat`. -/
noncomputable def hHatR : ℝ :=
  Real.logb 2 (trapSumReal NQUAD boxcarFk) + Real.logb 2 (trapSumReal NQUAD boxcarGk) -
    boxcarKappa * (Real.logb 2 (trapSumReal NQUAD boxcarF) +
      Real.logb 2 (trapSumReal NQUAD boxcarG))

/-- Discrete 96-node log-convolution approximation `L_hat(j)`. -/
noncomputable def lHatR (j : ℕ) : ℝ :=
  Real.logb 2 (pHatR j) -
    (Real.logb 2 (trapSumReal NQUAD boxcarF) + Real.logb 2 (trapSumReal NQUAD boxcarG))

/-- Discrete 96-node conditional expectation approximation `B_hat(j)`. -/
noncomputable def bHatR (j : ℕ) : ℝ :=
  yHatR j / pHatR j -
    (Real.logb 2 (trapSumReal NQUAD boxcarF) + Real.logb 2 (trapSumReal NQUAD boxcarG))

/-- Discrete 96-node filtering gain approximation `U_hat(j)`. -/
noncomputable def uHatR (j : ℕ) : ℝ := lHatR j + (boxcarKappa - 1) * bHatR j - hHatR
/-- Discrete 96-node filtering cost approximation `V_hat(j)`. -/
noncomputable def vHatR (j : ℕ) : ℝ := (2 - boxcarKappa) * bHatR j - 2 * lHatR j + hHatR

lemma pConvFn_mem (j : Fin 49) : (pConvFn j.1).Mem (pHatR j.1) := by
  rw [pConvFn_eq j]
  unfold pConvComp pHatR trapSumReal
  rw [inv_mul_eq_div]
  refine dDivNat_mem (n := NQUAD) (dFoldAdd_mem fun i => ?_) (by decide)
  have h1 := fNodeFn_mem ⟨symIdx (i.1 + j.1), symIdx_lt _⟩
  have h2 := gNodeFn_mem ⟨symIdx i.1, symIdx_lt _⟩
  rw [even_periodic_symIdx boxcarF_even boxcarF_per (i.1 + j.1)] at h1
  rw [even_periodic_symIdx boxcarG_even boxcarG_per i.1] at h2
  have hadd : quadNode (i.1 + j.1) = quadNode j.1 + 2 * Real.pi * (i.1 : ℝ) / (NQUAD : ℝ) := by
    unfold quadNode; push_cast; ring
  rw [hadd] at h1
  exact dMul_mem h1 h2

lemma yConvFn_mem (j : Fin 49) : (yConvFn j.1).Mem (yHatR j.1) := by
  rw [yConvFn_eq j]
  unfold yConvComp yHatR trapSumReal
  rw [inv_mul_eq_div]
  refine dDivNat_mem (n := NQUAD) (dFoldAdd_mem fun i => ?_) (by decide)
  have hf := fNodeFn_mem ⟨symIdx (i.1 + j.1), symIdx_lt _⟩
  have hg := gNodeFn_mem ⟨symIdx i.1, symIdx_lt _⟩
  have hr := rNodeFn_mem ⟨symIdx (i.1 + j.1), symIdx_lt _⟩
  have hs := sNodeFn_mem ⟨symIdx i.1, symIdx_lt _⟩
  rw [even_periodic_symIdx boxcarF_even boxcarF_per (i.1 + j.1)] at hf
  rw [even_periodic_symIdx boxcarG_even boxcarG_per i.1] at hg
  rw [even_periodic_symIdx boxcarR_even boxcarR_per (i.1 + j.1)] at hr
  rw [even_periodic_symIdx boxcarS_even boxcarS_per i.1] at hs
  have hadd : quadNode (i.1 + j.1) = quadNode j.1 + 2 * Real.pi * (i.1 : ℝ) / (NQUAD : ℝ) := by
    unfold quadNode; push_cast; ring
  rw [hadd] at hf hr
  exact dMul_mem (dMul_mem hf hg) (dAdd_mem hr hs)

lemma dLogZ_vals_mem :
    dLogZfVal.Mem (Real.logb 2 (trapSumReal NQUAD boxcarF)) ∧
    dLogZgVal.Mem (Real.logb 2 (trapSumReal NQUAD boxcarG)) ∧
    dLogZfkVal.Mem (Real.logb 2 (trapSumReal NQUAD boxcarFk)) ∧
    dLogZgkVal.Mem (Real.logb 2 (trapSumReal NQUAD boxcarGk)) ∧
    dHHatVal.Mem hHatR := by
  have h := dLogZ_vals_eq
  have h1 : dLogZfVal.Mem (Real.logb 2 (trapSumReal NQUAD boxcarF)) := by
    rw [h.1]; exact dLog2_mem dZfHat_mem h.2.2.2.2.2.1
  have h2 : dLogZgVal.Mem (Real.logb 2 (trapSumReal NQUAD boxcarG)) := by
    rw [h.2.1]; exact dLog2_mem dZgHat_mem h.2.2.2.2.2.2.1
  have h3 : dLogZfkVal.Mem (Real.logb 2 (trapSumReal NQUAD boxcarFk)) := by
    rw [h.2.2.1]; exact dLog2_mem dZfkHat_mem h.2.2.2.2.2.2.2.1
  have h4 : dLogZgkVal.Mem (Real.logb 2 (trapSumReal NQUAD boxcarGk)) := by
    rw [h.2.2.2.1]; exact dLog2_mem dZgkHat_mem h.2.2.2.2.2.2.2.2
  have h5 : dHHatVal.Mem hHatR := by
    rw [h.2.2.2.2.1]
    exact dSub_mem (dAdd_mem h3 h4) (dMul_mem dKappa_mem (dAdd_mem h1 h2))
  exact ⟨h1, h2, h3, h4, h5⟩

lemma uHatFn_vHatFn_mem (j : Fin 49) :
    (uHatFn j.1).Mem (uHatR j.1) ∧ (vHatFn j.1).Mem (vHatR j.1) := by
  have hlog := dLogZ_vals_mem
  have huv := uv_ok_all j
  have hlogP := logPConvFn_eq j
  have hP := pConvFn_mem j
  have hY := yConvFn_mem j
  have hL : (dSub (logPConvFn j.1) (dAdd dLogZfVal dLogZgVal)).Mem (lHatR j.1) := by
    rw [hlogP.1]
    exact dSub_mem (dLog2_mem hP hlogP.2) (dAdd_mem hlog.1 hlog.2.1)
  have hB : (dSub (dDiv (yConvFn j.1) (pConvFn j.1)) (dAdd dLogZfVal dLogZgVal)).Mem (bHatR j.1) :=
    dSub_mem (dDiv_mem hY hP huv.2.2) (dAdd_mem hlog.1 hlog.2.1)
  constructor
  · rw [huv.1]; unfold uHatComp uHatR
    exact dSub_mem (dAdd_mem hL (dMul_mem (dSub_mem dKappa_mem dOne_mem) hB)) hlog.2.2.2.2
  · rw [huv.2.1]; unfold vHatComp vHatR
    have h2 : (dOfInt 2).Mem (2 : ℝ) := by simpa using dOfInt_mem 2
    exact dAdd_mem (dSub_mem (dMul_mem (dSub_mem h2 dKappa_mem) hB)
      (by simpa using dScaleInt_mem 2 hL)) hlog.2.2.2.2

end Papers.subset_sum_product_0488
