module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.subset_sum_product_0488.BoxcarCertificate

/-!
# Boxcar-10 Finite-Circle Filtering Data & Lemma 3.2 Convergence

Proves finite-circle KL nonnegativity (`0 <= finD`, `0 <= finD - finA`, `0 <= finD - finE`,
`0 <= finV`) and effective convergence (`exists Q0, forall Q >= Q0`) over arbitrary finite
circles `ZMod Q` (supporting BOTH `Q = P` for Subset Sum AND `Q = (P - 1) * (n * N0 + 1)`
for Subset Product!).
-/

@[expose] public section

namespace Papers.subset_sum_product_0488

open scoped BigOperators

/-! ### Part 5: Lemma 3.2 (Finite-Circle Filtering Data & KL Nonnegativity on `ZMod Q`) -/

section FiniteCircle

variable (Q : ℕ) [NeZero Q]

/-- Angle on `ZMod Q`: `angQ Q x = 2 * pi * x.val / Q`. -/
noncomputable def angQ (x : ZMod Q) : ℝ := 2 * Real.pi * (x.val : ℝ) / (Q : ℝ)

/-- Finite-circle normalization `Z_f(Q) = avg_w boxcarF(angQ Q w)`. -/
noncomputable def finZf : ℝ := (∑ w : ZMod Q, boxcarF (angQ Q w)) / (Q : ℝ)
/-- Finite-circle normalization `Z_g(Q) = avg_w boxcarG(angQ Q w)`. -/
noncomputable def finZg : ℝ := (∑ w : ZMod Q, boxcarG (angQ Q w)) / (Q : ℝ)
/-- Finite-circle tilted normalization `Z_{f,kappa}(Q) = avg_w boxcarFk(angQ Q w)`. -/
noncomputable def finZfk : ℝ := (∑ w : ZMod Q, boxcarFk (angQ Q w)) / (Q : ℝ)
/-- Finite-circle tilted normalization `Z_{g,kappa}(Q) = avg_w boxcarGk(angQ Q w)`. -/
noncomputable def finZgk : ℝ := (∑ w : ZMod Q, boxcarGk (angQ Q w)) / (Q : ℝ)

/-- Normalized finite-circle left filter density `finf Q y`. -/
noncomputable def finf (y : ZMod Q) : ℝ := boxcarF (angQ Q y) / finZf Q
/-- Normalized finite-circle right filter density `fing Q w`. -/
noncomputable def fing (w : ZMod Q) : ℝ := boxcarG (angQ Q w) / finZg Q
/-- Normalized finite-circle tilted left density `finfStar Q y`. -/
noncomputable def finfStar (y : ZMod Q) : ℝ := boxcarFk (angQ Q y) / finZfk Q
/-- Normalized finite-circle tilted right density `fingStar Q w`. -/
noncomputable def fingStar (w : ZMod Q) : ℝ := boxcarGk (angQ Q w) / finZgk Q

/-- Finite-circle convolution `finQ Q x = avg_w finf(x + w) * fing(w)`. -/
noncomputable def finQ (x : ZMod Q) : ℝ :=
  (∑ w : ZMod Q, finf Q (x + w) * fing Q w) / (Q : ℝ)

/-- Finite-circle conditional kernel `finK Q x w = finf(x + w) * fing(w) / finQ(x)`. -/
noncomputable def finK (x w : ZMod Q) : ℝ :=
  (finf Q (x + w) * fing Q w) / finQ Q x

/-- Finite-circle conditional KL divergence `finD Q x = E_{K_x}[log_2 K_x]`. -/
noncomputable def finD (x : ZMod Q) : ℝ :=
  (∑ w : ZMod Q, finK Q x w * Real.logb 2 (finK Q x w)) / (Q : ℝ)

/-- Finite-circle left tilted log-density average `finA Q x = E_{K_x}[log_2 f_*(x + w)]`. -/
noncomputable def finA (x : ZMod Q) : ℝ :=
  (∑ w : ZMod Q, finK Q x w * Real.logb 2 (finfStar Q (x + w))) / (Q : ℝ)

/-- Finite-circle right tilted log-density average `finE Q x = E_{K_x}[log_2 g_*(w)]`. -/
noncomputable def finE (x : ZMod Q) : ℝ :=
  (∑ w : ZMod Q, finK Q x w * Real.logb 2 (fingStar Q w)) / (Q : ℝ)

/-- Finite-circle filtering gain `finU Q x = finA Q x + finE Q x - finD Q x`. -/
noncomputable def finU (x : ZMod Q) : ℝ := finA Q x + finE Q x - finD Q x
/-- Finite-circle filtering cost `finV Q x = 2 * finD Q x - finA Q x - finE Q x`. -/
noncomputable def finV (x : ZMod Q) : ℝ := 2 * finD Q x - finA Q x - finE Q x

/-- Generic finite Gibbs/KL nonnegativity on `ZMod Q`:
for any positive `p, q : ZMod Q -> R` averaging to `1`, `(1/Q) sum p(w) log_2(p(w) / q(w)) >= 0`. -/
theorem finite_kl_nonneg {p q : ZMod Q → ℝ}
    (hp : ∀ w, 0 < p w) (hq : ∀ w, 0 < q w)
    (hp_avg : (∑ w : ZMod Q, p w) / (Q : ℝ) = 1)
    (hq_avg : (∑ w : ZMod Q, q w) / (Q : ℝ) = 1) :
    0 ≤ (∑ w : ZMod Q, p w * Real.logb 2 (p w / q w)) / (Q : ℝ) := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (NeZero.pos Q)
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hstep : ∀ w : ZMod Q, (p w - q w) / Real.log 2 ≤ p w * Real.logb 2 (p w / q w) := by
    intro w
    have hlog := Real.log_le_sub_one_of_pos (div_pos (hq w) (hp w))
    have hneg : -Real.log (q w / p w) = Real.log (p w / q w) := by
      rw [← Real.log_inv, inv_div]
    have h1 : 1 - q w / p w ≤ Real.log (p w / q w) := by linarith
    have h2 : p w * (1 - q w / p w) ≤ p w * Real.log (p w / q w) :=
      mul_le_mul_of_nonneg_left h1 (hp w).le
    have h3 : p w * (1 - q w / p w) = p w - q w := by field_simp [(hp w).ne']
    rw [h3] at h2
    rw [Real.logb, mul_div_assoc']
    exact div_le_div_of_nonneg_right h2 hln2.le
  have hsum : (∑ w : ZMod Q, (p w - q w) / Real.log 2) / (Q : ℝ) ≤
      (∑ w : ZMod Q, p w * Real.logb 2 (p w / q w)) / (Q : ℝ) :=
    div_le_div_of_nonneg_right (Finset.sum_le_sum fun w _ => hstep w) hQpos.le
  have hzero : (∑ w : ZMod Q, (p w - q w) / Real.log 2) / (Q : ℝ) = 0 := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib, div_right_comm, sub_div, hp_avg, hq_avg,
      sub_self, zero_div]
  linarith

/-- **Lemma 3.2(a): Exact Finite-Circle KL Nonnegativity (eq. 3.3):**
for ANY modulus `Q >= 1` (prime OR composite!), `0 <= finD Q x`, `0 <= finD Q x - finA Q x`,
`0 <= finD Q x - finE Q x`, and hence `0 <= finV Q x`. -/
theorem boxcar10_finite_kl_nonneg (x : ZMod Q) :
    0 ≤ finD Q x ∧ 0 ≤ finD Q x - finA Q x ∧ 0 ≤ finD Q x - finE Q x ∧ 0 ≤ finV Q x := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (NeZero.pos Q)
  have hFpos : ∀ y, 0 < boxcarF y := fun y => Real.rpow_pos_of_pos (by norm_num) _
  have hGpos : ∀ y, 0 < boxcarG y := fun y => Real.rpow_pos_of_pos (by norm_num) _
  have hFkpos : ∀ y, 0 < boxcarFk y := fun y => Real.rpow_pos_of_pos (by norm_num) _
  have hGkpos : ∀ y, 0 < boxcarGk y := fun y => Real.rpow_pos_of_pos (by norm_num) _
  have hZf_pos : 0 < finZf Q := div_pos (Finset.sum_pos (fun w _ =>
    hFpos _) Finset.univ_nonempty) hQpos
  have hZg_pos : 0 < finZg Q := div_pos (Finset.sum_pos (fun w _ =>
    hGpos _) Finset.univ_nonempty) hQpos
  have hZfk_pos : 0 < finZfk Q := div_pos (Finset.sum_pos (fun w _ =>
    hFkpos _) Finset.univ_nonempty) hQpos
  have hZgk_pos : 0 < finZgk Q := div_pos (Finset.sum_pos (fun w _ =>
    hGkpos _) Finset.univ_nonempty) hQpos
  have hf_pos : ∀ y, 0 < finf Q y := fun y => div_pos (hFpos _) hZf_pos
  have hg_pos : ∀ w, 0 < fing Q w := fun w => div_pos (hGpos _) hZg_pos
  have hfS_pos : ∀ y, 0 < finfStar Q y := fun y => div_pos (hFkpos _) hZfk_pos
  have hgS_pos : ∀ w, 0 < fingStar Q w := fun w => div_pos (hGkpos _) hZgk_pos
  have hfinQ_pos : 0 < finQ Q x :=
    div_pos (Finset.sum_pos (fun w _ => mul_pos (hf_pos _) (hg_pos _)) Finset.univ_nonempty) hQpos
  have hK_pos : ∀ w, 0 < finK Q x w := fun w => div_pos (mul_pos (hf_pos _) (hg_pos _)) hfinQ_pos
  have hK_avg : (∑ w : ZMod Q, finK Q x w) / (Q : ℝ) = 1 := by
    unfold finK; rw [← Finset.sum_div, div_right_comm]; exact div_self hfinQ_pos.ne'
  have hfS_avg : (∑ w : ZMod Q, finfStar Q (x + w)) / (Q : ℝ) = 1 := by
    have hsh := Fintype.sum_equiv (Equiv.addLeft x) (fun w => finfStar Q (x + w)) (fun w =>
      finfStar Q w)
      (fun _ => rfl)
    rw [hsh]; unfold finfStar; rw [← Finset.sum_div, div_right_comm]; exact div_self hZfk_pos.ne'
  have hgS_avg : (∑ w : ZMod Q, fingStar Q w) / (Q : ℝ) = 1 := by
    unfold fingStar; rw [← Finset.sum_div, div_right_comm]; exact div_self hZgk_pos.ne'
  have hD : 0 ≤ finD Q x := by
    have h := finite_kl_nonneg Q hK_pos (fun _ => zero_lt_one) hK_avg (by simp)
    simpa [finD] using h
  have hDA : 0 ≤ finD Q x - finA Q x := by
    have h := finite_kl_nonneg Q hK_pos (fun w => hfS_pos (x + w)) hK_avg hfS_avg
    have heq : (∑ w : ZMod Q, finK Q x w * Real.logb 2 (finK Q x w / finfStar Q (x +
      w))) / (Q : ℝ) =
        finD Q x - finA Q x := by
      unfold finD finA
      rw [← sub_div, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun w _ => ?_
      rw [Real.logb_div (hK_pos w).ne' (hfS_pos _).ne', mul_sub]
    rwa [heq] at h
  have hDE : 0 ≤ finD Q x - finE Q x := by
    have h := finite_kl_nonneg Q hK_pos hgS_pos hK_avg hgS_avg
    have heq : (∑ w : ZMod Q, finK Q x w * Real.logb 2 (finK Q x w / fingStar Q w)) / (Q : ℝ) =
        finD Q x - finE Q x := by
      unfold finD finE
      rw [← sub_div, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun w _ => ?_
      rw [Real.logb_div (hK_pos w).ne' (hgS_pos _).ne', mul_sub]
    rwa [heq] at h
  have hV : 0 ≤ finV Q x := by unfold finV; linarith
  exact ⟨hD, hDA, hDE, hV⟩

/-- Helper: Riemann sum of a `2*pi`-periodic function on `ZMod Q` equals `trapSumReal Q`. -/
lemma sum_zmod_eq_trapSumReal (h : ℝ → ℝ) :
    (∑ w : ZMod Q, h (angQ Q w)) / (Q : ℝ) = trapSumReal Q h := by
  unfold trapSumReal angQ
  rw [inv_mul_eq_div]
  congr 1
  symm
  let e : Fin Q ≃ ZMod Q :=
    { toFun := fun j => (j.val : ZMod Q)
      invFun := fun w => ⟨w.val, w.val_lt⟩
      left_inv := fun j => Fin.ext (ZMod.val_natCast_of_lt j.2)
      right_inv := fun w => ZMod.natCast_zmod_val w }
  exact Fintype.sum_equiv e _ _ fun j => by
    have hval : (e j).val = j.val := ZMod.val_natCast_of_lt j.2
    rw [hval]

/-- Helper: finite-circle `finU` and `finV` agree with the algebraic formulas `(L, B, H)` on `ZMod
Q`. -/
lemma finU_finV_algebraic (x : ZMod Q) :
    let P_Q := (∑ w : ZMod Q, boxcarF (angQ Q (x + w)) * boxcarG (angQ Q w)) / (Q : ℝ)
    let Y_Q := (∑ w : ZMod Q, boxcarF (angQ Q (x + w)) * boxcarG (angQ Q w) *
        (boxcarR (angQ Q (x + w)) + boxcarS (angQ Q w))) / (Q : ℝ)
    let H_Q := Real.logb 2 (finZfk Q) + Real.logb 2 (finZgk Q) -
        boxcarKappa * (Real.logb 2 (finZf Q) + Real.logb 2 (finZg Q))
    let L_Q := Real.logb 2 P_Q - (Real.logb 2 (finZf Q) + Real.logb 2 (finZg Q))
    let B_Q := Y_Q / P_Q - (Real.logb 2 (finZf Q) + Real.logb 2 (finZg Q))
    finU Q x = L_Q + (boxcarKappa - 1) * B_Q - H_Q ∧
    finV Q x = (2 - boxcarKappa) * B_Q - 2 * L_Q + H_Q := by
  intro P_Q Y_Q H_Q L_Q B_Q
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (NeZero.pos Q)
  have hZf_pos : 0 < finZf Q := div_pos (Finset.sum_pos (fun _ _ => Real.rpow_pos_of_pos (by
    norm_num) _) Finset.univ_nonempty) hQpos
  have hZg_pos : 0 < finZg Q := div_pos (Finset.sum_pos (fun _ _ => Real.rpow_pos_of_pos (by
    norm_num) _) Finset.univ_nonempty) hQpos
  have hZfk_pos : 0 < finZfk Q := div_pos (Finset.sum_pos (fun _ _ => Real.rpow_pos_of_pos (by
    norm_num) _) Finset.univ_nonempty) hQpos
  have hZgk_pos : 0 < finZgk Q := div_pos (Finset.sum_pos (fun _ _ => Real.rpow_pos_of_pos (by
    norm_num) _) Finset.univ_nonempty) hQpos
  have hPQ_pos : 0 < P_Q := div_pos (Finset.sum_pos (fun _ _ => mul_pos (Real.rpow_pos_of_pos (by
    norm_num) _)
    (Real.rpow_pos_of_pos (by norm_num) _)) Finset.univ_nonempty) hQpos
  have hfinQ_eq : finQ Q x = P_Q / (finZf Q * finZg Q) := by
    unfold finQ finf fing; dsimp only [P_Q]
    have h1 : ∀ w : ZMod Q, boxcarF (angQ Q (x + w)) / finZf Q * (boxcarG (angQ Q w) / finZg Q) =
        (boxcarF (angQ Q (x + w)) * boxcarG (angQ Q w)) / (finZf Q * finZg Q) := fun w => by ring
    simp_rw [h1, ← Finset.sum_div]; ring
  have hK_eq : ∀ w : ZMod Q, finK Q x w = boxcarF (angQ Q (x + w)) * boxcarG (angQ Q w) / P_Q :=
    fun w => by
    unfold finK finf fing; rw [hfinQ_eq]
    field_simp [hZf_pos.ne', hZg_pos.ne', hPQ_pos.ne']
  have hK_sum : (∑ w : ZMod Q, finK Q x w) / (Q : ℝ) = 1 := by
    simp_rw [hK_eq, ← Finset.sum_div, div_right_comm]; exact div_self hPQ_pos.ne'
  have hD_eq : finD Q x = B_Q - L_Q := by
    unfold finD
    have hlogK : ∀ w : ZMod Q, Real.logb 2 (finK Q x w) =
        boxcarR (angQ Q (x + w)) + boxcarS (angQ Q w) - Real.logb 2 P_Q := fun w => by
      rw [hK_eq w]
      unfold boxcarF boxcarG
      rw [Real.logb_div (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
        (Real.rpow_pos_of_pos (by norm_num) _)).ne' hPQ_pos.ne',
        Real.logb_mul (Real.rpow_pos_of_pos (by norm_num) _).ne' (Real.rpow_pos_of_pos (by
          norm_num) _).ne',
        Real.logb_rpow (by norm_num) (by norm_num), Real.logb_rpow (by norm_num) (by norm_num)]
    simp_rw [hlogK, mul_sub, Finset.sum_sub_distrib, sub_div]
    rw [← Finset.sum_mul, mul_div_right_comm, hK_sum, one_mul]
    have hnum : (∑ w : ZMod Q, finK Q x w * (boxcarR (angQ Q (x + w)) +
      boxcarS (angQ Q w))) / (Q : ℝ) =
        Y_Q / P_Q := by
      simp_rw [hK_eq, div_mul_eq_mul_div, ← Finset.sum_div, div_right_comm]; rfl
    rw [hnum]; dsimp only [B_Q, L_Q]; ring
  have hAE_eq : finA Q x + finE Q x = boxcarKappa * B_Q - H_Q := by
    unfold finA finE
    rw [← add_div, ← Finset.sum_add_distrib]
    have hlogAE : ∀ w : ZMod Q,
        finK Q x w * Real.logb 2 (finfStar Q (x + w)) + finK Q x w * Real.logb 2 (fingStar Q w) =
        boxcarKappa * (finK Q x w * (boxcarR (angQ Q (x + w)) + boxcarS (angQ Q w))) -
        finK Q x w * (Real.logb 2 (finZfk Q) + Real.logb 2 (finZgk Q)) := fun w => by
      unfold finfStar fingStar boxcarFk boxcarGk
      rw [Real.logb_div (Real.rpow_pos_of_pos (by norm_num) _).ne' hZfk_pos.ne',
          Real.logb_div (Real.rpow_pos_of_pos (by norm_num) _).ne' hZgk_pos.ne',
          Real.logb_rpow (by norm_num) (by norm_num), Real.logb_rpow (by norm_num) (by norm_num)]
      ring
    simp_rw [hlogAE, Finset.sum_sub_distrib, sub_div]
    rw [← Finset.mul_sum, ← Finset.sum_mul, mul_div_assoc, mul_div_right_comm, hK_sum, one_mul]
    have hnum : (∑ w : ZMod Q, finK Q x w * (boxcarR (angQ Q (x + w)) +
      boxcarS (angQ Q w))) / (Q : ℝ) =
        Y_Q / P_Q := by
      simp_rw [hK_eq, div_mul_eq_mul_div, ← Finset.sum_div, div_right_comm]; rfl
    rw [hnum]; dsimp only [B_Q, H_Q]; ring
  constructor
  · unfold finU; rw [hAE_eq, hD_eq]; ring
  · unfold finV; linarith [hAE_eq, hD_eq]

/-- Compact Lipschitz constant helper for `C^1` `2*pi`-periodic real functions. -/
private lemma exists_lipschitz_of_periodic_c1 {h : ℝ → ℝ}
    (hper : Function.Periodic h (2 * Real.pi)) (hdiff : Differentiable ℝ h)
    (hderiv_cont : Continuous (deriv h)) :
    ∃ L ≥ 0, ∀ x y : ℝ, |h x - h y| ≤ L * |x - y| := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
    hderiv_cont.continuousOn
  refine ⟨max M 0, le_max_right M 0, fun x y => ?_⟩
  have hbd : ∀ t : ℝ, ‖deriv h t‖ ≤ max M 0 := fun t => by
    -- Reduce `t` modulo `2*pi` into `[0, 2*pi]`
    set k : ℤ := Int.floor (t / (2 * Real.pi))
    set r : ℝ := t - (k : ℝ) * (2 * Real.pi)
    have hr_mem : r ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
      have h1 := Int.floor_le (t / (2 * Real.pi))
      have h2 := Int.lt_floor_add_one (t / (2 * Real.pi))
      constructor
      · have := (le_div_iff₀ two_pi_pos).mp h1; dsimp only [r]; linarith
      · have := (div_lt_iff₀ two_pi_pos).mp h2; dsimp only [r]; linarith
    have hderiv_per : deriv h t = deriv h r := by
      have hshift : (fun u => h (u + (k : ℝ) * (2 * Real.pi))) = h := by
        funext u; simpa [zsmul_eq_mul] using hper.int_mul k u
      have hd1 : HasDerivAt h (deriv h r) r := (hdiff r).hasDerivAt
      have hd2 : HasDerivAt (fun u => h (u + (k : ℝ) * (2 * Real.pi))) (deriv h t) r := by
        have ht : id r + (k : ℝ) * (2 * Real.pi) = t := by dsimp only [r, id]; ring
        have hdt : HasDerivAt h (deriv h t) (id r + (k : ℝ) * (2 * Real.pi)) := by
          rw [ht]; exact (hdiff t).hasDerivAt
        have hcomp := hdt.comp r ((hasDerivAt_id r).add_const ((k : ℝ) * (2 * Real.pi)))
        simpa [Function.comp_def] using hcomp
      rw [hshift] at hd2
      exact hd2.unique hd1
    rw [hderiv_per]
    exact (hM r hr_mem).trans (le_max_left M 0)
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := h) (f' := deriv h) (s := Set.univ) (C := max M 0)
    (fun t _ => (hdiff t).hasDerivAt.hasDerivWithinAt)
    (fun t _ => hbd t) convex_univ (Set.mem_univ y) (Set.mem_univ x)
  simpa [Real.norm_eq_abs, abs_sub_comm] using hmv

end FiniteCircle

/-- Elementary bound: for `0 <= t <= 1`, `2^t - 1 <= 2 * log 2 * t`. -/
private lemma two_rpow_sub_one_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (2 : ℝ) ^ t - 1 ≤ 2 * Real.log 2 * t := by
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hu0 : 0 ≤ Real.log 2 * t := mul_nonneg hln2_pos.le ht0
  have hu1 : Real.log 2 * t ≤ 1 := by
    have hln2_le : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    nlinarith
  have hexp := Real.exp_bound (x := Real.log 2 * t) (n := 2)
    (by rw [abs_of_nonneg hu0]; exact hu1) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    pow_zero, pow_one, Nat.cast_one, div_one, zero_add] at hexp
  have h1 := (abs_le.mp hexp).2
  rw [abs_of_nonneg hu0] at h1
  have hsq : (Real.log 2 * t) ^ 2 ≤ Real.log 2 * t := by nlinarith
  norm_num at h1
  nlinarith

/-- Smoothness (`ContDiff ℝ 2`) of `boxcarU` and `boxcarV` from holomorphic extensions. -/
private lemma boxcar_contDiff_U_V
    (hZf_pos : 0 < boxcarZf) (hZg_pos : 0 < boxcarZg)
    (hP_pos_lb : ∀ x : ℝ, (57 / 100 : ℝ) * (boxcarZf * boxcarZg) ≤ boxcarP x)
    (hF_cont : Continuous boxcarF) (hG_cont : Continuous boxcarG)
    (hR_cont : Continuous boxcarR) (hS_cont : Continuous boxcarS) :
    ContDiff ℝ 2 boxcarU ∧ ContDiff ℝ 2 boxcarV := by
  have hQ_cd : ContDiff ℝ 2 (fun x : ℝ => boxcarQ x) := by
    have h1 := (boxcarQ_C_diff.contDiff (n := (2 : ℕ))).restrict_scalars ℝ
    have hre : boxcarQ = fun x : ℝ => (boxcarQC (x : ℂ)).re := funext fun x => by
      have hqr : boxcarQC (x : ℂ) = (boxcarQ x : ℂ) := by
        unfold boxcarQC boxcarQ boxcarP
        have hfun : (fun w : ℝ => boxcarfC ((x : ℂ) + (w : ℂ)) * boxcargC (w : ℂ)) =
            fun w : ℝ => (((boxcarF (x + w) * boxcarG w) / (boxcarZf * boxcarZg) : ℝ) : ℂ) := by
          funext w; rw [← Complex.ofReal_add, boxcarf_C_ofReal, boxcarg_C_ofReal]
          unfold boxcarf boxcarg; push_cast; ring
        rw [hfun, circleAvg_ofReal]; unfold circleAvgReal; rw [intervalIntegral.integral_div];
          push_cast; ring
      rw [hqr]; simp
    rw [hre]; exact Complex.reCLM.contDiff.comp (h1.comp Complex.ofRealCLM.contDiff)
  have hP_cd : ContDiff ℝ 2 boxcarP := by
    have hEq : boxcarP = fun x => boxcarQ x * (boxcarZf * boxcarZg) := funext fun x => by
      unfold boxcarQ; field_simp [(mul_pos hZf_pos hZg_pos).ne']
    rw [hEq]; exact hQ_cd.mul contDiff_const
  have hQB_cd : ContDiff ℝ 2
      (fun x : ℝ => boxcarY x - (Real.logb 2 boxcarZf + Real.logb 2 boxcarZg) * boxcarP x) := by
    have h1 := ((boxcarQB_num_diff (Real.logb 2 boxcarZf + Real.logb 2 boxcarZg)).contDiff
      (n := (2 : ℕ))).restrict_scalars ℝ
    have hre : (fun x : ℝ => boxcarY x - (Real.logb 2 boxcarZf + Real.logb 2 boxcarZg) *
      boxcarP x) =
        fun x : ℝ => (boxcarZf * boxcarZg) * (circleAvg (fun w : ℝ =>
          boxcarfC ((x : ℂ) + (w : ℂ)) * boxcargC (w : ℂ) *
            (boxcarRC ((x : ℂ) + (w : ℂ)) + boxcarSC (w : ℂ) -
              ((Real.logb 2 boxcarZf + Real.logb 2 boxcarZg : ℝ) : ℂ)))).re := by
      funext x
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
      rw [hfun, circleAvg_ofReal, Complex.ofReal_re]
      unfold boxcarY boxcarP circleAvgReal
      have hcont2 : Continuous (fun w : ℝ => boxcarF (x + w) * boxcarG w) :=
        (hF_cont.comp (continuous_const.add continuous_id)).mul hG_cont
      have hcont1 : Continuous (fun w : ℝ => boxcarF (x + w) * boxcarG w * (boxcarR (x + w) +
        boxcarS w)) :=
        hcont2.mul ((hR_cont.comp (continuous_const.add continuous_id)).add hS_cont)
      rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
        (hcont1.intervalIntegrable _ _)
        ((hcont2.const_mul _).intervalIntegrable _ _), intervalIntegral.integral_const_mul]
      have hZne : boxcarZf * boxcarZg ≠ 0 := (mul_pos hZf_pos hZg_pos).ne'
      field_simp [hZne]
    rw [hre]; exact contDiff_const.mul (Complex.reCLM.contDiff.comp
      (h1.comp Complex.ofRealCLM.contDiff))
  have hP_ne : ∀ x : ℝ, boxcarP x ≠ 0 := fun x =>
    (lt_of_lt_of_le (mul_pos (by norm_num) (mul_pos hZf_pos hZg_pos)) (hP_pos_lb x)).ne'
  have hL_cd : ContDiff ℝ 2 boxcarL := ((hP_cd.log hP_ne).div_const (Real.log 2)).sub contDiff_const
  have hB_cd : ContDiff ℝ 2 boxcarB := by
    have hEq : boxcarB = fun x =>
        (boxcarY x - (Real.logb 2 boxcarZf + Real.logb 2 boxcarZg) * boxcarP x) / boxcarP x := by
      funext x; unfold boxcarB; field_simp [hP_ne x]
    rw [hEq]; exact hQB_cd.div hP_cd hP_ne
  exact ⟨(hL_cd.add (contDiff_const.mul hB_cd)).sub contDiff_const,
    ((contDiff_const.mul hB_cd).sub (contDiff_const.mul hL_cd)).add contDiff_const⟩

/-- Helper: an entire function whose restriction to `ℝ` is real-valued is `C^1`. -/
private lemma boxcar_c1_of_entire {f_C : ℂ → ℂ} {f : ℝ → ℝ}
    (hdiff : Differentiable ℂ f_C) (hofReal : ∀ x : ℝ, f_C (x : ℂ) = (f x : ℂ)) :
    Differentiable ℝ f ∧ Continuous (deriv f) := by
  have hcd : ContDiff ℝ 2 f := by
    have hC := (hdiff.contDiff (n := (2 : ℕ))).restrict_scalars ℝ
    have hre : f = fun x : ℝ => (f_C (x : ℂ)).re := funext fun x => by
      rw [hofReal]; simp
    rw [hre]
    exact Complex.reCLM.contDiff.comp (hC.comp Complex.ofRealCLM.contDiff)
  exact ⟨hcd.differentiable (by norm_num), hcd.continuous_deriv (by norm_num)⟩

/-- Helper: a continuous `2*pi`-periodic function is globally bounded. -/
private lemma boxcar_periodic_bdd {f : ℝ → ℝ}
    (hper : Function.Periodic f (2 * Real.pi)) (hcont : Continuous f) :
    ∃ M ≥ 0, ∀ x : ℝ, |f x| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max M 0, le_max_right M 0, fun x => ?_⟩
  set k : ℤ := Int.floor (x / (2 * Real.pi))
  set r : ℝ := x - (k : ℝ) * (2 * Real.pi)
  have hr : r ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
    have h1 := Int.floor_le (x / (2 * Real.pi))
    have h2 := Int.lt_floor_add_one (x / (2 * Real.pi))
    exact ⟨by have := (le_div_iff₀ two_pi_pos).mp h1; dsimp only [r]; linarith,
           by have := (div_lt_iff₀ two_pi_pos).mp h2; dsimp only [r]; linarith⟩
  have hfx : f x = f r := by
    have hx : x = r + (k : ℝ) * (2 * Real.pi) := by dsimp only [r]; ring
    rw [hx]; simpa [zsmul_eq_mul] using hper.int_mul k r
  rw [hfx]
  have hle : |f r| ≤ M := by simpa [Real.norm_eq_abs] using hM r hr
  exact hle.trans (le_max_left M 0)

/-- Uniform `O(1/Q)` approximation of `finU` and `finV` to `boxcarU` and `boxcarV` on `ZMod Q`. -/
theorem boxcar10_finUV_error_rate :
    ∃ (Q₁ : ℕ) (eU eV : ℝ), 0 < Q₁ ∧ 0 ≤ eU ∧ 0 ≤ eV ∧
      ∀ Q : ℕ, Q₁ ≤ Q → ∀ [NeZero Q] (x : ZMod Q),
        |finU Q x - boxcarU (angQ Q x)| ≤ eU / (Q : ℝ) ∧
        |finV Q x - boxcarV (angQ Q x)| ≤ eV / (Q : ℝ) := by
  have hF_c1 := boxcar_c1_of_entire boxcarF_C_diff boxcarF_C_ofReal
  have hG_c1 := boxcar_c1_of_entire boxcarG_C_diff boxcarG_C_ofReal
  have hFk_c1 := boxcar_c1_of_entire boxcarFk_C_diff boxcarFk_C_ofReal
  have hGk_c1 := boxcar_c1_of_entire boxcarGk_C_diff boxcarGk_C_ofReal
  have hR_c1 := boxcar_c1_of_entire boxcarR_C_diff boxcarR_C_ofReal
  have hS_c1 := boxcar_c1_of_entire boxcarS_C_diff boxcarS_C_ofReal
  obtain ⟨LF, hLF_nn, hLF⟩ := exists_lipschitz_of_periodic_c1 boxcarF_per hF_c1.1 hF_c1.2
  obtain ⟨LG, hLG_nn, hLG⟩ := exists_lipschitz_of_periodic_c1 boxcarG_per hG_c1.1 hG_c1.2
  obtain ⟨LFk, hLFk_nn, hLFk⟩ := exists_lipschitz_of_periodic_c1 boxcarFk_per hFk_c1.1 hFk_c1.2
  obtain ⟨LGk, hLGk_nn, hLGk⟩ := exists_lipschitz_of_periodic_c1 boxcarGk_per hGk_c1.1 hGk_c1.2
  obtain ⟨LR, hLR_nn, hLR⟩ := exists_lipschitz_of_periodic_c1 boxcarR_per hR_c1.1 hR_c1.2
  obtain ⟨LS, hLS_nn, hLS⟩ := exists_lipschitz_of_periodic_c1 boxcarS_per hS_c1.1 hS_c1.2
  obtain ⟨MF, hMF_nn, hMF⟩ := boxcar_periodic_bdd boxcarF_per hF_c1.1.continuous
  obtain ⟨MG, hMG_nn, hMG⟩ := boxcar_periodic_bdd boxcarG_per hG_c1.1.continuous
  obtain ⟨MR, hMR_nn, hMR⟩ := boxcar_periodic_bdd boxcarR_per hR_c1.1.continuous
  obtain ⟨MS, hMS_nn, hMS⟩ := boxcar_periodic_bdd boxcarS_per hS_c1.1.continuous
  have hZf_pos : 0 < boxcarZf := by
    have hc := boxcar_strip_dyad_checks
    exact lt_of_lt_of_le (div_pos (Int.cast_pos.mpr hc.2.2.1) dscale_pos) boxcar_inner_log_errors.1
  have hZg_pos : 0 < boxcarZg := by
    have hc := boxcar_strip_dyad_checks
    exact lt_of_lt_of_le (div_pos (Int.cast_pos.mpr hc.2.2.2.1) dscale_pos)
      boxcar_inner_log_errors.2.1
  have hZfk_pos : 0 < boxcarZfk := by
    have hc := boxcar_strip_dyad_checks
    have h1 := (abs_le.mp boxcar_inner_quad_errors.2.2.1).2
    have h2 := dZfkHat_mem.1
    have hlo : (zfkTrueLo : ℝ) / (DSCALE : ℝ) ≤ boxcarZfk := by
      unfold zfkTrueLo; push_cast; rw [sub_div]; linarith
    exact lt_of_lt_of_le (div_pos (Int.cast_pos.mpr hc.2.2.2.2.1) dscale_pos) hlo
  have hZgk_pos : 0 < boxcarZgk := by
    have hc := boxcar_strip_dyad_checks
    have h1 := (abs_le.mp boxcar_inner_quad_errors.2.2.2.1).2
    have h2 := dZgkHat_mem.1
    have hlo : (zgkTrueLo : ℝ) / (DSCALE : ℝ) ≤ boxcarZgk := by
      unfold zgkTrueLo; push_cast; rw [sub_div]; linarith
    exact lt_of_lt_of_le (div_pos (Int.cast_pos.mpr hc.2.2.2.2.2.1) dscale_pos) hlo
  have hP_pos_lb : ∀ x : ℝ, (57 / 100 : ℝ) * (boxcarZf * boxcarZg) ≤ boxcarP x := fun x => by
    have hQ := boxcar10_Q_strip_bound (z := (x : ℂ)) (by simp [closedStrip]; norm_num)
    have hQ_ofReal : boxcarQC (x : ℂ) = (boxcarQ x : ℂ) := by
      unfold boxcarQC boxcarQ boxcarP
      have hfun : (fun w : ℝ => boxcarfC ((x : ℂ) + (w : ℂ)) * boxcargC (w : ℂ)) =
          fun w : ℝ => (((boxcarF (x + w) * boxcarG w) / (boxcarZf * boxcarZg) : ℝ) : ℂ) := by
        funext w
        rw [← Complex.ofReal_add, boxcarf_C_ofReal, boxcarg_C_ofReal]
        unfold boxcarf boxcarg; push_cast; ring
      rw [hfun, circleAvg_ofReal]; unfold circleAvgReal; rw [intervalIntegral.integral_div]
      push_cast; ring
    rw [hQ_ofReal] at hQ
    have habs : |boxcarQ x - 1| ≤ 43 / 100 := by
      simpa [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real] using hQ
    have hqge : (57 / 100 : ℝ) ≤ boxcarQ x := by linarith [(abs_le.mp habs).1]
    unfold boxcarQ at hqge
    exact (le_div_iff₀ (mul_pos hZf_pos hZg_pos)).mp hqge
  set LP : ℝ := LF * MG + MF * LG
  set LY : ℝ := LP * (MR + MS) + (MF * MG) * (LR + LS)
  have hLP_nn : 0 ≤ LP := by positivity
  have hLY_nn : 0 ≤ LY := by positivity
  have hP_lip : ∀ x w₁ w₂ : ℝ,
      |boxcarF (x + w₁) * boxcarG w₁ - boxcarF (x + w₂) * boxcarG w₂| ≤ LP * |w₁ - w₂| := by
    intro x w₁ w₂
    have hid : boxcarF (x + w₁) * boxcarG w₁ - boxcarF (x + w₂) * boxcarG w₂ =
        (boxcarF (x + w₁) - boxcarF (x + w₂)) * boxcarG w₁ +
        boxcarF (x + w₂) * (boxcarG w₁ - boxcarG w₂) := by ring
    rw [hid]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 : |boxcarF (x + w₁) - boxcarF (x + w₂)| ≤ LF * |w₁ - w₂| := by
      simpa [show (x + w₁) - (x + w₂) = w₁ - w₂ by ring] using hLF (x + w₁) (x + w₂)
    have h2 := hLG w₁ w₂
    have h3 := mul_le_mul h1 (hMG w₁) (abs_nonneg _) (mul_nonneg hLF_nn (abs_nonneg _))
    have h4 := mul_le_mul (hMF (x + w₂)) h2 (abs_nonneg _) hMF_nn
    dsimp only [LP]; linarith
  have hY_lip : ∀ x w₁ w₂ : ℝ,
      |boxcarF (x + w₁) * boxcarG w₁ * (boxcarR (x + w₁) + boxcarS w₁) -
       boxcarF (x + w₂) * boxcarG w₂ * (boxcarR (x + w₂) + boxcarS w₂)| ≤ LY * |w₁ - w₂| := by
    intro x w₁ w₂
    have hid : boxcarF (x + w₁) * boxcarG w₁ * (boxcarR (x + w₁) + boxcarS w₁) -
        boxcarF (x + w₂) * boxcarG w₂ * (boxcarR (x + w₂) + boxcarS w₂) =
        (boxcarF (x + w₁) * boxcarG w₁ - boxcarF (x + w₂) * boxcarG w₂) * (boxcarR (x + w₁) +
          boxcarS w₁) +
        (boxcarF (x + w₂) * boxcarG w₂) * ((boxcarR (x + w₁) - boxcarR (x + w₂)) + (boxcarS w₁ -
          boxcarS w₂)) := by
      ring
    rw [hid]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul]
    have h1 := hP_lip x w₁ w₂
    have h2 : |boxcarR (x + w₁) + boxcarS w₁| ≤ MR + MS :=
      (abs_add_le _ _).trans (add_le_add (hMR _) (hMS _))
    have h3 : |boxcarF (x + w₂)| * |boxcarG w₂| ≤ MF * MG :=
      mul_le_mul (hMF _) (hMG _) (abs_nonneg _) hMF_nn
    have h4 : |(boxcarR (x + w₁) - boxcarR (x + w₂)) + (boxcarS w₁ - boxcarS w₂)| ≤
        (LR + LS) * |w₁ - w₂| := by
      refine (abs_add_le _ _).trans ?_
      have hR1 : |boxcarR (x + w₁) - boxcarR (x + w₂)| ≤ LR * |w₁ - w₂| := by
        simpa [show (x + w₁) - (x + w₂) = w₁ - w₂ by ring] using hLR (x + w₁) (x + w₂)
      linarith [hLS w₁ w₂]
    have h5 := mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hLP_nn (abs_nonneg _))
    have h6 := mul_le_mul h3 h4 (abs_nonneg _) (mul_nonneg hMF_nn hMG_nn)
    dsimp only [LY]; linarith
  set P_lo : ℝ := (57 / 100 : ℝ) * (boxcarZf * boxcarZg)
  have hP_lo_pos : 0 < P_lo := mul_pos (by norm_num) (mul_pos hZf_pos hZg_pos)
  set m_min : ℝ := min (min boxcarZf boxcarZg) (min (min boxcarZfk boxcarZgk) P_lo)
  have hm_min_pos : 0 < m_min := lt_min (lt_min hZf_pos hZg_pos) (lt_min (lt_min
    hZfk_pos hZgk_pos) hP_lo_pos)
  set L_in : ℝ := max (max LF LG) (max (max LFk LGk) (max LP LY))
  have hL_in_nn : 0 ≤ L_in := le_trans hLF_nn (le_trans (le_max_left _ _) (le_max_left _ _))
  set M_Y : ℝ := MF * MG * (MR + MS)
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set eZ_c : ℝ := 2 * Real.pi * L_in / ((m_min / 2) * Real.log 2)
  set eB_c : ℝ := 2 * Real.pi * L_in / (m_min / 2) + M_Y * (2 * Real.pi * L_in) / ((m_min
    / 2) * P_lo) + 2 * eZ_c
  set eL_c : ℝ := 3 * eZ_c
  set eH_c : ℝ := (2 + 2 * boxcarKappa) * eZ_c
  set eU_c : ℝ := eL_c + (boxcarKappa - 1) * eB_c + eH_c
  set eV_c : ℝ := (2 - boxcarKappa) * eB_c + 2 * eL_c + eH_c
  have heZ_nn : 0 ≤ eZ_c := by positivity
  have heL_nn : 0 ≤ eL_c := by positivity
  have heH_nn : 0 ≤ eH_c := mul_nonneg (by unfold boxcarKappa; norm_num) heZ_nn
  have hMY_nn : 0 ≤ M_Y := by positivity
  have heB_nn : 0 ≤ eB_c := by positivity
  have heU_nn : 0 ≤ eU_c := by
    have hk1 : 0 ≤ boxcarKappa - 1 := by unfold boxcarKappa; norm_num
    linarith [mul_nonneg hk1 heB_nn]
  have heV_nn : 0 ≤ eV_c := by
    have hk2 : 0 ≤ 2 - boxcarKappa := by unfold boxcarKappa; norm_num
    linarith [mul_nonneg hk2 heB_nn]
  obtain ⟨Q₁, hQ₁⟩ := exists_nat_gt (max (4 * Real.pi * L_in / m_min + 1) 1)
  have hQ₁_pos : 0 < Q₁ := by
    have : (1 : ℝ) < (Q₁ : ℝ) := lt_of_le_of_lt (le_max_right _ _) hQ₁
    exact_mod_cast (lt_trans zero_lt_one this)
  refine ⟨Q₁, eU_c, eV_c, hQ₁_pos, heU_nn, heV_nn, fun Q hQQ _ => ?_⟩
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hQ₁_pos hQQ)
  have hB1 : 2 * Real.pi * L_in / (Q : ℝ) ≤ m_min / 2 := by
    have h1 : 4 * Real.pi * L_in / m_min < (Q : ℝ) := by
      have hgt : 4 * Real.pi * L_in / m_min + 1 < (Q : ℝ) :=
        lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hQ₁ (Nat.cast_le.mpr hQQ))
      linarith
    rw [div_le_iff₀ hQ_pos]
    have := (div_lt_iff₀ hm_min_pos).mp h1
    linarith
  have hfinZf_err : |finZf Q - boxcarZf| ≤ 2 * Real.pi * L_in / (Q : ℝ) := by
    have h := riemann_sum_lipschitz_error (NeZero.pos Q) hLF_nn hF_c1.1.continuous hLF
    rw [← sum_zmod_eq_trapSumReal Q boxcarF] at h
    exact h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_trans (le_max_left _ _) (le_max_left _ _)) two_pi_pos.le) hQ_pos.le)
  have hfinZg_err : |finZg Q - boxcarZg| ≤ 2 * Real.pi * L_in / (Q : ℝ) := by
    have h := riemann_sum_lipschitz_error (NeZero.pos Q) hLG_nn hG_c1.1.continuous hLG
    rw [← sum_zmod_eq_trapSumReal Q boxcarG] at h
    exact h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_trans (le_max_right _ _) (le_max_left _ _)) two_pi_pos.le) hQ_pos.le)
  have hfinZfk_err : |finZfk Q - boxcarZfk| ≤ 2 * Real.pi * L_in / (Q : ℝ) := by
    have h := riemann_sum_lipschitz_error (NeZero.pos Q) hLFk_nn hFk_c1.1.continuous hLFk
    rw [← sum_zmod_eq_trapSumReal Q boxcarFk] at h
    exact h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
        (le_max_right _ _))) two_pi_pos.le) hQ_pos.le)
  have hfinZgk_err : |finZgk Q - boxcarZgk| ≤ 2 * Real.pi * L_in / (Q : ℝ) := by
    have h := riemann_sum_lipschitz_error (NeZero.pos Q) hLGk_nn hGk_c1.1.continuous hLGk
    rw [← sum_zmod_eq_trapSumReal Q boxcarGk] at h
    exact h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
        (le_max_right _ _))) two_pi_pos.le) hQ_pos.le)
  suffices hUV_err : ∀ x : ZMod Q,
      |finU Q x - boxcarU (angQ Q x)| ≤ eU_c / (Q : ℝ) ∧
      |finV Q x - boxcarV (angQ Q x)| ≤ eV_c / (Q : ℝ) from hUV_err
  intro x
  set P_Q := (∑ w : ZMod Q, boxcarF (angQ Q (x + w)) * boxcarG (angQ Q w)) / (Q : ℝ)
  set Y_Q := (∑ w : ZMod Q, boxcarF (angQ Q (x + w)) * boxcarG (angQ Q w) *
      (boxcarR (angQ Q (x + w)) + boxcarS (angQ Q w))) / (Q : ℝ)
  -- Periodicity of `boxcarF` and `boxcarR` lets us replace `angQ Q (x + w)` by `angQ Q x + angQ Q
  -- w`!
  have hang_add : ∀ w : ZMod Q, ∃ k : ℕ, angQ Q x + angQ Q w =
    angQ Q (x + w) + (k : ℝ) * (2 * Real.pi) := fun w => by
    refine ⟨(x.val + w.val) / Q, ?_⟩
    unfold angQ
    rw [ZMod.val_add]
    have hdiv : x.val + w.val = Q * ((x.val + w.val) / Q) + (x.val + w.val) % Q :=
      (Nat.div_add_mod (x.val + w.val) Q).symm
    have hR : (x.val : ℝ) + (w.val : ℝ) = (Q : ℝ) * (((x.val + w.val) / Q : ℕ) : ℝ) +
        (((x.val + w.val) % Q : ℕ) : ℝ) := by exact_mod_cast hdiv
    field_simp [hQ_pos.ne']
    linarith
  have hF_add : ∀ w : ZMod Q, boxcarF (angQ Q (x + w)) = boxcarF (angQ Q x + angQ Q w) := fun w =>
    by
    obtain ⟨k, hk⟩ := hang_add w
    rw [hk]; symm; simpa [nsmul_eq_mul] using boxcarF_per.nat_mul k (angQ Q (x + w))
  have hR_add : ∀ w : ZMod Q, boxcarR (angQ Q (x + w)) = boxcarR (angQ Q x + angQ Q w) := fun w =>
    by
    obtain ⟨k, hk⟩ := hang_add w
    rw [hk]; symm; simpa [nsmul_eq_mul] using boxcarR_per.nat_mul k (angQ Q (x + w))
  have hP_err : |P_Q - boxcarP (angQ Q x)| ≤ 2 * Real.pi * L_in / (Q : ℝ) := by
    have hPQ_eq : P_Q = trapSumReal Q (fun w => boxcarF (angQ Q x + w) * boxcarG w) := by
      dsimp only [P_Q]; simp_rw [hF_add]
      exact sum_zmod_eq_trapSumReal Q (fun w => boxcarF (angQ Q x + w) * boxcarG w)
    rw [hPQ_eq]
    have h := riemann_sum_lipschitz_error (NeZero.pos Q) hLP_nn
      ((hF_c1.1.continuous.comp (continuous_const.add continuous_id)).mul hG_c1.1.continuous)
      (hP_lip (angQ Q x))
    exact h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
        (le_max_right _ _))) two_pi_pos.le) hQ_pos.le)
  have hY_err : |Y_Q - boxcarY (angQ Q x)| ≤ 2 * Real.pi * L_in / (Q : ℝ) := by
    have hYQ_eq : Y_Q = trapSumReal Q (fun w => boxcarF (angQ Q x + w) * boxcarG w *
        (boxcarR (angQ Q x + w) + boxcarS w)) := by
      dsimp only [Y_Q]; simp_rw [hF_add, hR_add]
      exact sum_zmod_eq_trapSumReal Q (fun w => boxcarF (angQ Q x + w) * boxcarG w *
        (boxcarR (angQ Q x + w) + boxcarS w))
    rw [hYQ_eq]
    have h := riemann_sum_lipschitz_error (NeZero.pos Q) hLY_nn
      (((hF_c1.1.continuous.comp (continuous_const.add continuous_id)).mul hG_c1.1.continuous).mul
        ((hR_c1.1.continuous.comp (continuous_const.add continuous_id)).add hS_c1.1.continuous))
      (hY_lip (angQ Q x))
    exact h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_max_right _ _))) two_pi_pos.le) hQ_pos.le)
  -- MVT log bounds using common lower bound `m_min / 2 > 0`:
  have hm2_pos : 0 < m_min / 2 := half_pos hm_min_pos
  have hlog_err : ∀ {a b : ℝ}, m_min ≤ b → |a - b| ≤ 2 * Real.pi * L_in / (Q : ℝ) →
      |Real.logb 2 a - Real.logb 2 b| ≤ eZ_c / (Q : ℝ) := by
    intro a b hb hab
    have ha_lo : m_min / 2 ≤ a := by linarith [(abs_le.mp hab).1]
    have hb_lo : m_min / 2 ≤ b := by linarith
    refine (abs_logb_sub_le hm2_pos ha_lo hb_lo).trans ?_
    dsimp only [eZ_c]
    rw [div_right_comm]
    exact div_le_div_of_nonneg_right hab (mul_pos hm2_pos hln2_pos).le
  have heZf := hlog_err (le_trans (min_le_left _ _) (min_le_left _ _)) hfinZf_err
  have heZg := hlog_err (le_trans (min_le_left _ _) (min_le_right _ _)) hfinZg_err
  have heZfk := hlog_err (le_trans (min_le_right _ _) (le_trans (min_le_left _ _)
    (min_le_left _ _))) hfinZfk_err
  have heZgk := hlog_err (le_trans (min_le_right _ _) (le_trans (min_le_left _ _)
    (min_le_right _ _))) hfinZgk_err
  have heP := hlog_err (le_trans (min_le_right _ _) (min_le_right _ _) |>.trans (hP_pos_lb
    (angQ Q x))) hP_err
  have hPQ_lo : m_min / 2 ≤ P_Q := by
    have hPb : m_min ≤ boxcarP (angQ Q x) :=
      (le_trans (min_le_right _ _) (min_le_right _ _)).trans (hP_pos_lb (angQ Q x))
    linarith [(abs_le.mp hP_err).1]
  have hP_pos_x : 0 < boxcarP (angQ Q x) := lt_of_lt_of_le hP_lo_pos (hP_pos_lb (angQ Q x))
  have hY_abs_le : |boxcarY (angQ Q x)| ≤ M_Y := by
    unfold boxcarY circleAvgReal
    have hbd : ∀ w : ℝ, |boxcarF (angQ Q x + w) * boxcarG w * (boxcarR (angQ Q x + w) +
      boxcarS w)| ≤ M_Y := fun w => by
      rw [abs_mul, abs_mul]
      have h1 : |boxcarF (angQ Q x + w)| * |boxcarG w| ≤ MF * MG :=
        mul_le_mul (hMF _) (hMG _) (abs_nonneg _) hMF_nn
      have h2 : |boxcarR (angQ Q x + w) + boxcarS w| ≤ MR + MS :=
        (abs_add_le _ _).trans (add_le_add (hMR _) (hMS _))
      exact mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hMF_nn hMG_nn)
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun w : ℝ => boxcarF (angQ Q x + w) * boxcarG w * (boxcarR (angQ Q x + w) +
        boxcarS w))
      (a := (0 : ℝ)) (b := 2 * Real.pi) (C := M_Y) (fun w _ => by
        rw [Real.norm_eq_abs]; exact hbd w)
    rw [abs_mul, abs_of_pos (inv_pos.mpr two_pi_pos)]
    have h1 : |∫ w in (0 : ℝ)..(2 * Real.pi), boxcarF (angQ Q x + w) * boxcarG w *
        (boxcarR (angQ Q x + w) + boxcarS w)| ≤ M_Y * (2 * Real.pi) := by
      simpa [Real.norm_eq_abs, abs_of_pos two_pi_pos] using hint
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr two_pi_pos).le
    rwa [← mul_assoc, mul_comm (2 * Real.pi)⁻¹ M_Y, mul_assoc, inv_mul_cancel₀ two_pi_pos.ne',
      mul_one] at h2
  have hYP_err : |Y_Q / P_Q - boxcarY (angQ Q x) / boxcarP (angQ Q x)| ≤
      (2 * Real.pi * L_in / (m_min / 2) + M_Y * (2 * Real.pi * L_in) / ((m_min
        / 2) * P_lo)) / (Q : ℝ) := by
    have hid : Y_Q / P_Q - boxcarY (angQ Q x) / boxcarP (angQ Q x) =
        (Y_Q - boxcarY (angQ Q x)) / P_Q +
        (boxcarY (angQ Q x) * (boxcarP (angQ Q x) - P_Q)) / (P_Q * boxcarP (angQ Q x)) := by
      field_simp [(lt_of_lt_of_le hm2_pos hPQ_lo).ne', hP_pos_x.ne']; ring
    rw [hid, add_div]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div, abs_of_pos (lt_of_lt_of_le hm2_pos hPQ_lo), div_right_comm]
      exact div_le_div₀ (by positivity) hY_err hm2_pos hPQ_lo
    · rw [abs_div, abs_mul, abs_of_pos (mul_pos (lt_of_lt_of_le hm2_pos hPQ_lo) hP_pos_x),
        abs_sub_comm (boxcarP (angQ Q x)) P_Q]
      have hrew : M_Y * (2 * Real.pi * L_in) / (m_min / 2 * P_lo) / (Q : ℝ) =
          (M_Y * (2 * Real.pi * L_in / (Q : ℝ))) / (m_min / 2 * P_lo) := by ring
      rw [hrew]
      exact div_le_div₀ (by positivity)
        (mul_le_mul hY_abs_le hP_err (abs_nonneg _) (by positivity))
        (mul_pos hm2_pos hP_lo_pos)
        (mul_le_mul hPQ_lo (hP_pos_lb (angQ Q x)) hP_lo_pos.le (lt_of_lt_of_le hm2_pos hPQ_lo).le)
  obtain ⟨hUalg, hValg⟩ := finU_finV_algebraic Q x
  set L_Q := Real.logb 2 P_Q - (Real.logb 2 (finZf Q) + Real.logb 2 (finZg Q))
  set B_Q := Y_Q / P_Q - (Real.logb 2 (finZf Q) + Real.logb 2 (finZg Q))
  set H_Q := Real.logb 2 (finZfk Q) + Real.logb 2 (finZgk Q) -
      boxcarKappa * (Real.logb 2 (finZf Q) + Real.logb 2 (finZg Q))
  have heL : |L_Q - boxcarL (angQ Q x)| ≤ eL_c / (Q : ℝ) := by
    have hd : L_Q - boxcarL (angQ Q x) =
        (Real.logb 2 P_Q - Real.logb 2 (boxcarP (angQ Q x))) +
        (-(Real.logb 2 (finZf Q) - Real.logb 2 boxcarZf) +
         -(Real.logb 2 (finZg Q) - Real.logb 2 boxcarZg)) := by
      dsimp only [L_Q]; unfold boxcarL; ring
    rw [hd]
    have h1 := abs_add_le (Real.logb 2 P_Q - Real.logb 2 (boxcarP (angQ Q x)))
      (-(Real.logb 2 (finZf Q) - Real.logb 2 boxcarZf) +
       -(Real.logb 2 (finZg Q) - Real.logb 2 boxcarZg))
    have h2 := abs_add_le (-(Real.logb 2 (finZf Q) - Real.logb 2 boxcarZf))
      (-(Real.logb 2 (finZg Q) - Real.logb 2 boxcarZg))
    rw [abs_neg, abs_neg] at h2
    have hrew : eL_c / (Q : ℝ) = 3 * (eZ_c / (Q : ℝ)) := by dsimp only [eL_c]; ring
    rw [hrew]; linarith
  have heB : |B_Q - boxcarB (angQ Q x)| ≤ eB_c / (Q : ℝ) := by
    have hd : B_Q - boxcarB (angQ Q x) =
        (Y_Q / P_Q - boxcarY (angQ Q x) / boxcarP (angQ Q x)) +
        (-(Real.logb 2 (finZf Q) - Real.logb 2 boxcarZf) +
         -(Real.logb 2 (finZg Q) - Real.logb 2 boxcarZg)) := by
      dsimp only [B_Q]; unfold boxcarB; ring
    rw [hd]
    have h1 := abs_add_le (Y_Q / P_Q - boxcarY (angQ Q x) / boxcarP (angQ Q x))
      (-(Real.logb 2 (finZf Q) - Real.logb 2 boxcarZf) +
       -(Real.logb 2 (finZg Q) - Real.logb 2 boxcarZg))
    have h2 := abs_add_le (-(Real.logb 2 (finZf Q) - Real.logb 2 boxcarZf))
      (-(Real.logb 2 (finZg Q) - Real.logb 2 boxcarZg))
    rw [abs_neg, abs_neg] at h2
    have hrew : eB_c / (Q : ℝ) =
        (2 * Real.pi * L_in / (m_min / 2) + M_Y * (2 * Real.pi * L_in) / ((m_min
          / 2) * P_lo)) / (Q : ℝ) +
        2 * (eZ_c / (Q : ℝ)) := by dsimp only [eB_c]; ring
    rw [hrew]; linarith
  have heH : |H_Q - boxcarH| ≤ eH_c / (Q : ℝ) := by
    have hd : H_Q - boxcarH =
        ((Real.logb 2 (finZfk Q) - Real.logb 2 boxcarZfk) +
         (Real.logb 2 (finZgk Q) - Real.logb 2 boxcarZgk)) +
        (-(boxcarKappa * ((Real.logb 2 (finZf Q) - Real.logb 2 boxcarZf) +
                          (Real.logb 2 (finZg Q) - Real.logb 2 boxcarZg)))) := by
      dsimp only [H_Q]; unfold boxcarH; ring
    rw [hd]
    have h1 := abs_add_le
      ((Real.logb 2 (finZfk Q) - Real.logb 2 boxcarZfk) +
       (Real.logb 2 (finZgk Q) - Real.logb 2 boxcarZgk))
      (-(boxcarKappa * ((Real.logb 2 (finZf Q) - Real.logb 2 boxcarZf) +
                        (Real.logb 2 (finZg Q) - Real.logb 2 boxcarZg))))
    have h2 := abs_add_le (Real.logb 2 (finZfk Q) - Real.logb 2 boxcarZfk)
      (Real.logb 2 (finZgk Q) - Real.logb 2 boxcarZgk)
    have h3 := abs_add_le (Real.logb 2 (finZf Q) - Real.logb 2 boxcarZf)
      (Real.logb 2 (finZg Q) - Real.logb 2 boxcarZg)
    have hkpos : (0 : ℝ) < boxcarKappa := by unfold boxcarKappa; norm_num
    rw [abs_neg, abs_mul, abs_of_pos hkpos] at h1
    have h4 := mul_le_mul_of_nonneg_left h3 hkpos.le
    have h5 := mul_le_mul_of_nonneg_left (by linarith : |Real.logb 2 (finZf Q) -
      Real.logb 2 boxcarZf| +
      |Real.logb 2 (finZg Q) - Real.logb 2 boxcarZg| ≤ 2 * (eZ_c / (Q : ℝ))) hkpos.le
    have hrew : eH_c / (Q : ℝ) = 2 * (eZ_c / (Q : ℝ)) + boxcarKappa * (2 * (eZ_c / (Q : ℝ))) := by
      dsimp only [eH_c]; ring
    rw [hrew]; linarith
  constructor
  · rw [hUalg]
    have hd : (L_Q + (boxcarKappa - 1) * B_Q - H_Q) - boxcarU (angQ Q x) =
        ((L_Q - boxcarL (angQ Q x)) + (boxcarKappa - 1) * (B_Q - boxcarB (angQ Q x))) +
        (-(H_Q - boxcarH)) := by unfold boxcarU; ring
    rw [hd]
    have h1 := abs_add_le ((L_Q - boxcarL (angQ Q x)) + (boxcarKappa - 1) * (B_Q -
      boxcarB (angQ Q x)))
      (-(H_Q - boxcarH))
    have h2 := abs_add_le (L_Q - boxcarL (angQ Q x))
      ((boxcarKappa - 1) * (B_Q - boxcarB (angQ Q x)))
    rw [abs_neg] at h1
    rw [abs_mul, abs_of_pos (by unfold boxcarKappa; norm_num : (0 : ℝ) < boxcarKappa - 1)] at h2
    have h3 := mul_le_mul_of_nonneg_left heB
      (by unfold boxcarKappa; norm_num : (0 : ℝ) ≤ boxcarKappa - 1)
    have hrew : eU_c / (Q : ℝ) = eL_c / (Q : ℝ) + (boxcarKappa - 1) * (eB_c / (Q : ℝ)) +
      eH_c / (Q : ℝ) := by
      dsimp only [eU_c]; ring
    rw [hrew]; linarith
  · rw [hValg]
    have hd : ((2 - boxcarKappa) * B_Q - 2 * L_Q + H_Q) - boxcarV (angQ Q x) =
        ((2 - boxcarKappa) * (B_Q - boxcarB (angQ Q x)) + -(2 * (L_Q - boxcarL (angQ Q x)))) +
        (H_Q - boxcarH) := by unfold boxcarV; ring
    rw [hd]
    have h1 := abs_add_le ((2 - boxcarKappa) * (B_Q - boxcarB (angQ Q x)) + -(2 * (L_Q -
      boxcarL (angQ Q x))))
      (H_Q - boxcarH)
    have h2 := abs_add_le ((2 - boxcarKappa) * (B_Q - boxcarB (angQ Q x)))
      (-(2 * (L_Q - boxcarL (angQ Q x))))
    rw [abs_neg, abs_mul, abs_mul,
      abs_of_pos (by unfold boxcarKappa; norm_num : (0 : ℝ) < 2 - boxcarKappa),
      abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
    have h3 := mul_le_mul_of_nonneg_left heB
      (by unfold boxcarKappa; norm_num : (0 : ℝ) ≤ 2 - boxcarKappa)
    have hrew : eV_c / (Q : ℝ) = (2 - boxcarKappa) * (eB_c / (Q : ℝ)) + 2 * (eL_c / (Q : ℝ)) +
      eH_c / (Q : ℝ) := by
      dsimp only [eV_c]; ring
    rw [hrew]; linarith

/-- **Lemma 3.2 (Effective Finite-Circle Convergence for ANY `c1, c2, Delta, a`):**
if the continuous Boxcar-10 moments are strictly `< M_tgt`, then there exists `Q₀ : ℕ` such that
for EVERY modulus `Q >= Q₀` (prime OR composite!), BOTH finite-circle moments over `ZMod Q` are
strictly `< M_tgt`, and `finD >= 0`, `finD - finA >= 0`, `finD - finE >= 0`, `finV >= 0`. -/
theorem boxcar10_finite_circle_convergence {c1 c2 Delta a M_tgt : ℝ}
    (h1 : circleAvgReal (fun x => boxcarM2 x * (2 : ℝ) ^ (c1 * (Delta - boxcarU x))) < M_tgt)
    (h2 : circleAvgReal (fun x => boxcarM2 x * (2 : ℝ) ^ (c2 * (a * boxcarV x - boxcarU x))) <
      M_tgt) :
    ∃ Q₀ : ℕ, 0 < Q₀ ∧ ∀ Q : ℕ, Q₀ ≤ Q → ∀ [NeZero Q],
      (∑ x : ZMod Q, boxcarM2 (angQ Q x) * (2 : ℝ) ^ (c1 * (Delta - finU Q x))) / (Q : ℝ) < M_tgt ∧
      (∑ x : ZMod Q, boxcarM2 (angQ Q x) * (2 : ℝ) ^ (c2 * (a * finV Q x - finU Q x))) / (Q : ℝ) <
        M_tgt ∧
      (∀ x : ZMod Q, 0 ≤ finD Q x ∧ 0 ≤ finD Q x - finA Q x ∧ 0 ≤ finD Q x - finE Q x ∧ 0 ≤
        finV Q x) := by
  obtain ⟨Q₁, eU_c, eV_c, hQ₁_pos, heU_nn, heV_nn, hUV_all⟩ := boxcar10_finUV_error_rate
  have hF_c1 := boxcar_c1_of_entire boxcarF_C_diff boxcarF_C_ofReal
  have hG_c1 := boxcar_c1_of_entire boxcarG_C_diff boxcarG_C_ofReal
  have hR_c1 := boxcar_c1_of_entire boxcarR_C_diff boxcarR_C_ofReal
  have hS_c1 := boxcar_c1_of_entire boxcarS_C_diff boxcarS_C_ofReal
  have hZf_pos : 0 < boxcarZf := by
    have hc := boxcar_strip_dyad_checks
    exact lt_of_lt_of_le (div_pos (Int.cast_pos.mpr hc.2.2.1) dscale_pos) boxcar_inner_log_errors.1
  have hZg_pos : 0 < boxcarZg := by
    have hc := boxcar_strip_dyad_checks
    exact lt_of_lt_of_le (div_pos (Int.cast_pos.mpr hc.2.2.2.1) dscale_pos)
      boxcar_inner_log_errors.2.1
  have hP_pos_lb : ∀ x : ℝ, (57 / 100 : ℝ) * (boxcarZf * boxcarZg) ≤ boxcarP x := fun x => by
    have hQ := boxcar10_Q_strip_bound (z := (x : ℂ)) (by simp [closedStrip]; norm_num)
    have hQ_ofReal : boxcarQC (x : ℂ) = (boxcarQ x : ℂ) := by
      unfold boxcarQC boxcarQ boxcarP
      have hfun : (fun w : ℝ => boxcarfC ((x : ℂ) + (w : ℂ)) * boxcargC (w : ℂ)) =
          fun w : ℝ => (((boxcarF (x + w) * boxcarG w) / (boxcarZf * boxcarZg) : ℝ) : ℂ) := by
        funext w
        rw [← Complex.ofReal_add, boxcarf_C_ofReal, boxcarg_C_ofReal]
        unfold boxcarf boxcarg; push_cast; ring
      rw [hfun, circleAvg_ofReal]; unfold circleAvgReal; rw [intervalIntegral.integral_div]
      push_cast; ring
    rw [hQ_ofReal] at hQ
    have habs : |boxcarQ x - 1| ≤ 43 / 100 := by
      simpa [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real] using hQ
    have hqge : (57 / 100 : ℝ) ≤ boxcarQ x := by linarith [(abs_le.mp habs).1]
    unfold boxcarQ at hqge
    exact (le_div_iff₀ (mul_pos hZf_pos hZg_pos)).mp hqge
  set X1 : ℝ → ℝ := fun x => boxcarM2 x * (2 : ℝ) ^ (c1 * (Delta - boxcarU x))
  set X2 : ℝ → ℝ := fun x => boxcarM2 x * (2 : ℝ) ^ (c2 * (a * boxcarV x - boxcarU x))
  obtain ⟨hU_cd, hV_cd⟩ := boxcar_contDiff_U_V hZf_pos hZg_pos hP_pos_lb
    hF_c1.1.continuous hG_c1.1.continuous hR_c1.1.continuous hS_c1.1.continuous
  have hM2_cd : ContDiff ℝ 2 boxcarM2 := contDiff_const.add (contDiff_const.mul Real.contDiff_cos)
  have hX1_c1 : Differentiable ℝ X1 ∧ Continuous (deriv X1) := by
    have hX1_cd : ContDiff ℝ 2 X1 := by
      have hEq : X1 = fun x => boxcarM2 x * Real.exp (Real.log 2 * (c1 * (Delta - boxcarU x))) :=
        funext fun x => by dsimp only [X1]; rw [Real.rpow_def_of_pos (by norm_num)]
      rw [hEq]
      exact hM2_cd.mul (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_const.mul
        (contDiff_const.sub hU_cd))))
    exact ⟨hX1_cd.differentiable (by norm_num), hX1_cd.continuous_deriv (by norm_num)⟩
  have hX2_c1 : Differentiable ℝ X2 ∧ Continuous (deriv X2) := by
    have hX2_cd : ContDiff ℝ 2 X2 := by
      have hEq : X2 = fun x => boxcarM2 x * Real.exp (Real.log 2 * (c2 * (a * boxcarV x -
        boxcarU x))) :=
        funext fun x => by dsimp only [X2]; rw [Real.rpow_def_of_pos (by norm_num)]
      rw [hEq]
      exact hM2_cd.mul (Real.contDiff_exp.comp
        (contDiff_const.mul (contDiff_const.mul ((contDiff_const.mul hV_cd).sub hU_cd))))
    exact ⟨hX2_cd.differentiable (by norm_num), hX2_cd.continuous_deriv (by norm_num)⟩
  obtain ⟨LX1, hLX1_nn, hLX1⟩ := exists_lipschitz_of_periodic_c1
    (fun x => by dsimp only [X1]; unfold boxcarM2; rw [Real.cos_add_two_pi, boxcarU_per])
    hX1_c1.1 hX1_c1.2
  obtain ⟨LX2, hLX2_nn, hLX2⟩ := exists_lipschitz_of_periodic_c1
    (fun x => by dsimp only [X2]; unfold boxcarM2; rw [Real.cos_add_two_pi, boxcarU_per,
      boxcarV_per])
    hX2_c1.1 hX2_c1.2
  set gap : ℝ := min (M_tgt - circleAvgReal X1) (M_tgt - circleAvgReal X2)
  have hgap_pos : 0 < gap := lt_min (sub_pos.mpr h1) (sub_pos.mpr h2)
  obtain ⟨MX1, hMX1_nn, hMX1⟩ := boxcar_periodic_bdd
    (fun x => by dsimp only [X1]; unfold boxcarM2; rw [Real.cos_add_two_pi,
      boxcarU_per]) hX1_c1.1.continuous
  obtain ⟨MX2, hMX2_nn, hMX2⟩ := boxcar_periodic_bdd
    (fun x => by dsimp only [X2]; unfold boxcarM2; rw [Real.cos_add_two_pi, boxcarU_per,
      boxcarV_per]) hX2_c1.1.continuous
  set M_X : ℝ := max (max MX1 MX2) 1
  have hMX_pos : 0 < M_X := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C_sens : ℝ := (|c1| + |c2| * (|a| + 1)) * (eU_c + eV_c)
  have hC_sens_nn : 0 ≤ C_sens := mul_nonneg (by positivity) (add_nonneg heU_nn heV_nn)
  set B_req : ℝ := max (Q₁ : ℝ)
    (max (4 * Real.pi * max LX1 LX2 / gap + 1)
      (max (C_sens + 1) (4 * M_X * Real.log 2 * C_sens / gap + 1)))
  obtain ⟨Q₀, hQ₀⟩ := exists_nat_gt (max B_req 1)
  have hQ₀_pos : 0 < Q₀ := by
    have : (1 : ℝ) < (Q₀ : ℝ) := lt_of_le_of_lt (le_max_right _ _) hQ₀
    exact_mod_cast (lt_trans zero_lt_one this)
  refine ⟨Q₀, hQ₀_pos, fun Q hQQ _ => ?_⟩
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hQ₀_pos hQQ)
  have hQ_gt : B_req < (Q : ℝ) :=
    lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hQ₀ (Nat.cast_le.mpr hQQ))
  have hQQ₁ : Q₁ ≤ Q := by
    have hlt : (Q₁ : ℝ) < (Q : ℝ) := lt_of_le_of_lt (le_max_left _ _) hQ_gt
    exact_mod_cast hlt.le
  have hUV_err : ∀ x : ZMod Q,
      |finU Q x - boxcarU (angQ Q x)| ≤ eU_c / (Q : ℝ) ∧
      |finV Q x - boxcarV (angQ Q x)| ≤ eV_c / (Q : ℝ) := hUV_all Q hQQ₁
  have htwo_sub : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (2 : ℝ) ^ t - 1 ≤ 2 * Real.log 2 * t :=
    fun _ ht0 ht1 => two_rpow_sub_one_le ht0 ht1
  have hB_csens : C_sens / (Q : ℝ) ≤ 1 := by
    have h1 : C_sens < (Q : ℝ) := lt_of_le_of_lt (by
      have := le_max_left (C_sens + 1) (4 * M_X * Real.log 2 * C_sens / gap + 1)
      have := le_trans this (le_max_right (4 * Real.pi * max LX1 LX2 / gap + 1) _)
      have := le_trans this (le_max_right (Q₁ : ℝ) _)
      linarith) hQ_gt
    exact (div_le_one hQ_pos).mpr h1.le
  have hB_pert : M_X * (2 * Real.log 2 * (C_sens / (Q : ℝ))) < gap / 2 := by
    have h1 : 4 * M_X * Real.log 2 * C_sens / gap < (Q : ℝ) := lt_of_le_of_lt (by
      have := le_max_right (C_sens + 1) (4 * M_X * Real.log 2 * C_sens / gap + 1)
      have := le_trans this (le_max_right (4 * Real.pi * max LX1 LX2 / gap + 1) _)
      have := le_trans this (le_max_right (Q₁ : ℝ) _)
      linarith) hQ_gt
    have h2 := (div_lt_iff₀ hgap_pos).mp h1
    have h3 : M_X * (2 * Real.log 2 * C_sens) < (gap / 2) * (Q : ℝ) := by linarith
    have h4 := (div_lt_iff₀ hQ_pos).mpr h3
    simpa [mul_div_assoc] using h4
  have hB_riem : 2 * Real.pi * max LX1 LX2 / (Q : ℝ) < gap / 2 := by
    have h1 : 4 * Real.pi * max LX1 LX2 / gap < (Q : ℝ) := lt_of_le_of_lt (by
      have := le_max_left (4 * Real.pi * max LX1 LX2 / gap + 1)
        (max (C_sens + 1) (4 * M_X * Real.log 2 * C_sens / gap + 1))
      have := le_trans this (le_max_right (Q₁ : ℝ) _)
      linarith) hQ_gt
    have h2 := (div_lt_iff₀ hgap_pos).mp h1
    rw [div_lt_iff₀ hQ_pos]; linarith
  refine ⟨?_, ?_, fun x => boxcar10_finite_kl_nonneg Q x⟩
  · -- Finite moment 1 < M_tgt:
    have hpt : ∀ x : ZMod Q,
        boxcarM2 (angQ Q x) * (2 : ℝ) ^ (c1 * (Delta - finU Q x)) ≤
        X1 (angQ Q x) + M_X * (2 * Real.log 2 * (C_sens / (Q : ℝ))) := by
      intro x
      have hM2_nn : 0 ≤ boxcarM2 (angQ Q x) := by
        unfold boxcarM2; linarith [Real.neg_one_le_cos (angQ Q x)]
      have hX1_le : X1 (angQ Q x) ≤ M_X :=
        (le_abs_self _).trans ((hMX1 _).trans ((le_max_left _ _).trans (le_max_left _ _)))
      have hdiff_exp : c1 * (Delta - finU Q x) - c1 * (Delta - boxcarU (angQ Q x)) ≤
        C_sens / (Q : ℝ) := by
        have hid : c1 * (Delta - finU Q x) - c1 * (Delta - boxcarU (angQ Q x)) =
            -(c1 * (finU Q x - boxcarU (angQ Q x))) := by ring
        rw [hid]
        refine (le_abs_self _).trans ?_
        rw [abs_neg, abs_mul]
        calc
          |c1| * |finU Q x - boxcarU (angQ Q x)| ≤ |c1| * (eU_c / (Q : ℝ)) :=
            mul_le_mul_of_nonneg_left (hUV_err x).1 (abs_nonneg _)
          _ ≤ (|c1| + |c2| * (|a| + 1)) * ((eU_c + eV_c) / (Q : ℝ)) :=
                mul_le_mul
                  (by linarith [mul_nonneg (abs_nonneg c2) (by positivity : (0 : ℝ) ≤ |a| + 1)])
                  (div_le_div_of_nonneg_right (by linarith) hQ_pos.le)
                  (div_nonneg heU_nn hQ_pos.le) (by positivity)
          _ = C_sens / (Q : ℝ) := by dsimp only [C_sens]; ring
      have hmul : boxcarM2 (angQ Q x) * (2 : ℝ) ^ (c1 * (Delta - finU Q x)) ≤
          X1 (angQ Q x) * (2 : ℝ) ^ (C_sens / (Q : ℝ)) := by
        dsimp only [X1]
        rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        refine mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) hM2_nn
      have hsub := htwo_sub (C_sens / (Q : ℝ)) (div_nonneg hC_sens_nn hQ_pos.le) hB_csens
      have hdiff_le : X1 (angQ Q x) * ((2 : ℝ) ^ (C_sens / (Q : ℝ)) - 1) ≤
          M_X * (2 * Real.log 2 * (C_sens / (Q : ℝ))) :=
        mul_le_mul hX1_le hsub (by
          have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
            (div_nonneg hC_sens_nn hQ_pos.le)
          simpa using sub_nonneg.mpr this) hMX_pos.le
      linarith
    have hsum_le : (∑ x : ZMod Q, boxcarM2 (angQ Q x) * (2 : ℝ) ^ (c1 * (Delta -
      finU Q x))) / (Q : ℝ) ≤
        trapSumReal Q X1 + M_X * (2 * Real.log 2 * (C_sens / (Q : ℝ))) := by
      rw [← sum_zmod_eq_trapSumReal Q X1]
      calc
        (∑ x : ZMod Q, boxcarM2 (angQ Q x) * (2 : ℝ) ^ (c1 * (Delta - finU Q x))) / (Q : ℝ)
            ≤ (∑ x : ZMod Q, (X1 (angQ Q x) + M_X * (2 * Real.log 2 *
              (C_sens / (Q : ℝ))))) / (Q : ℝ) :=
              div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => hpt x) hQ_pos.le
        _ = (∑ x : ZMod Q, X1 (angQ Q x)) / (Q : ℝ) + M_X * (2 * Real.log 2 * (C_sens / (Q : ℝ))) :=
          by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
                nsmul_eq_mul, add_div, mul_div_cancel_left₀ _ hQ_pos.ne']
    have hriem := riemann_sum_lipschitz_error (NeZero.pos Q) hLX1_nn hX1_c1.1.continuous hLX1
    have hriem2 : trapSumReal Q X1 ≤ circleAvgReal X1 + 2 * Real.pi * max LX1 LX2 / (Q : ℝ) := by
      have hle : 2 * Real.pi * LX1 / (Q : ℝ) ≤ 2 * Real.pi * max LX1 LX2 / (Q : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (le_max_left _ _) two_pi_pos.le) hQ_pos.le
      linarith [(abs_le.mp hriem).2]
    have hgap1 : gap ≤ M_tgt - circleAvgReal X1 := min_le_left _ _
    linarith
  · -- Finite moment 2 < M_tgt:
    have hpt : ∀ x : ZMod Q,
        boxcarM2 (angQ Q x) * (2 : ℝ) ^ (c2 * (a * finV Q x - finU Q x)) ≤
        X2 (angQ Q x) + M_X * (2 * Real.log 2 * (C_sens / (Q : ℝ))) := by
      intro x
      have hM2_nn : 0 ≤ boxcarM2 (angQ Q x) := by
        unfold boxcarM2; linarith [Real.neg_one_le_cos (angQ Q x)]
      have hX2_le : X2 (angQ Q x) ≤ M_X :=
        (le_abs_self _).trans ((hMX2 _).trans ((le_max_right _ _).trans (le_max_left _ _)))
      have hdiff_exp : c2 * (a * finV Q x - finU Q x) - c2 * (a * boxcarV (angQ Q x) -
        boxcarU (angQ Q x)) ≤
          C_sens / (Q : ℝ) := by
        have hid : c2 * (a * finV Q x - finU Q x) - c2 * (a * boxcarV (angQ Q x) -
          boxcarU (angQ Q x)) =
            c2 * (a * (finV Q x - boxcarV (angQ Q x)) - (finU Q x - boxcarU (angQ Q x))) := by ring
        rw [hid]
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        have htri : |a * (finV Q x - boxcarV (angQ Q x)) - (finU Q x - boxcarU (angQ Q x))| ≤
            (|a| + 1) * ((eU_c + eV_c) / (Q : ℝ)) := by
          have h1 := abs_sub (a * (finV Q x - boxcarV (angQ Q x))) (finU Q x - boxcarU (angQ Q x))
          rw [abs_mul] at h1
          have h2 := mul_le_mul_of_nonneg_left (hUV_err x).2 (abs_nonneg a)
          have h3 := (hUV_err x).1
          have heU_nn' : 0 ≤ eU_c / (Q : ℝ) := (abs_nonneg _).trans h3
          have heV_nn' : 0 ≤ eV_c / (Q : ℝ) := (abs_nonneg _).trans (hUV_err x).2
          have h4 : |a| * (eV_c / (Q : ℝ)) ≤ |a| * (eU_c / (Q : ℝ) + eV_c / (Q : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg a)
          have h5 : eU_c / (Q : ℝ) ≤ 1 * (eU_c / (Q : ℝ) + eV_c / (Q : ℝ)) := by linarith
          rw [add_div, add_mul]
          linarith
        calc
          |c2| * |a * (finV Q x - boxcarV (angQ Q x)) - (finU Q x - boxcarU (angQ Q x))|
              ≤ |c2| * ((|a| + 1) * ((eU_c + eV_c) / (Q : ℝ))) :=
                mul_le_mul_of_nonneg_left htri (abs_nonneg _)
          _ = (|c2| * (|a| + 1)) * ((eU_c + eV_c) / (Q : ℝ)) := by ring
          _ ≤ (|c1| + |c2| * (|a| + 1)) * ((eU_c + eV_c) / (Q : ℝ)) :=
                mul_le_mul_of_nonneg_right (by linarith [abs_nonneg c1])
                  (div_nonneg (add_nonneg heU_nn heV_nn) hQ_pos.le)
          _ = C_sens / (Q : ℝ) := by dsimp only [C_sens]; ring
      have hmul : boxcarM2 (angQ Q x) * (2 : ℝ) ^ (c2 * (a * finV Q x - finU Q x)) ≤
          X2 (angQ Q x) * (2 : ℝ) ^ (C_sens / (Q : ℝ)) := by
        dsimp only [X2]
        rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        refine mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) hM2_nn
      have hsub := htwo_sub (C_sens / (Q : ℝ)) (div_nonneg hC_sens_nn hQ_pos.le) hB_csens
      have hdiff_le : X2 (angQ Q x) * ((2 : ℝ) ^ (C_sens / (Q : ℝ)) - 1) ≤
          M_X * (2 * Real.log 2 * (C_sens / (Q : ℝ))) :=
        mul_le_mul hX2_le hsub (by
          have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
            (div_nonneg hC_sens_nn hQ_pos.le)
          simpa using sub_nonneg.mpr this) hMX_pos.le
      linarith
    have hsum_le : (∑ x : ZMod Q, boxcarM2 (angQ Q x) * (2 : ℝ) ^ (c2 * (a * finV Q x -
      finU Q x))) / (Q : ℝ) ≤
        trapSumReal Q X2 + M_X * (2 * Real.log 2 * (C_sens / (Q : ℝ))) := by
      rw [← sum_zmod_eq_trapSumReal Q X2]
      calc
        (∑ x : ZMod Q, boxcarM2 (angQ Q x) * (2 : ℝ) ^ (c2 * (a * finV Q x - finU Q x))) / (Q : ℝ)
            ≤ (∑ x : ZMod Q, (X2 (angQ Q x) + M_X * (2 * Real.log 2 *
              (C_sens / (Q : ℝ))))) / (Q : ℝ) :=
              div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => hpt x) hQ_pos.le
        _ = (∑ x : ZMod Q, X2 (angQ Q x)) / (Q : ℝ) + M_X * (2 * Real.log 2 * (C_sens / (Q : ℝ))) :=
          by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
                nsmul_eq_mul,
                add_div, mul_div_cancel_left₀ _ hQ_pos.ne']
    have hriem := riemann_sum_lipschitz_error (NeZero.pos Q) hLX2_nn hX2_c1.1.continuous hLX2
    have hriem2 : trapSumReal Q X2 ≤ circleAvgReal X2 + 2 * Real.pi * max LX1 LX2 / (Q : ℝ) := by
      have hle : 2 * Real.pi * LX2 / (Q : ℝ) ≤ 2 * Real.pi * max LX1 LX2 / (Q : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (le_max_right _ _) two_pi_pos.le) hQ_pos.le
      linarith [(abs_le.mp hriem).2]
    have hgap2 : gap ≤ M_tgt - circleAvgReal X2 := min_le_right _ _
    linarith

/-- **Lemma 3.2 (Cert B, `0.48885 n`):**
for all sufficiently large moduli `Q` (prime or composite!), BOTH finite-circle moments are
strictly `< 2^(51753 / 100000)` and KL nonnegativity holds everywhere on `ZMod Q`. -/
theorem boxcar10_finite_circle_lemma_3_2_certB :
    ∃ Q₀ : ℕ, 0 < Q₀ ∧ ∀ Q : ℕ, Q₀ ≤ Q → ∀ [NeZero Q],
      (∑ x : ZMod Q, boxcarM2 (angQ Q x) *
        (2 : ℝ) ^ ((834 / 100 : ℝ) * ((2876 / 100000 : ℝ) - finU Q x))) / (Q : ℝ) <
        (2 : ℝ) ^ (51753 / 100000 : ℝ) ∧
      (∑ x : ZMod Q, boxcarM2 (angQ Q x) *
        (2 : ℝ) ^ ((814 / 100 : ℝ) * ((2876 / 46007 : ℝ) * finV Q x - finU Q x))) / (Q : ℝ) <
        (2 : ℝ) ^ (51753 / 100000 : ℝ) ∧
      (∀ x : ZMod Q, 0 ≤ finD Q x ∧ 0 ≤ finD Q x - finA Q x ∧ 0 ≤ finD Q x - finE Q x ∧ 0 ≤
        finV Q x) := by
  have hlt : (2 : ℝ) ^ (51748 / 100000 : ℝ) < (2 : ℝ) ^ (51753 / 100000 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  exact boxcar10_finite_circle_convergence
    (boxcar10_prop_3_1_certB.1.trans hlt) (boxcar10_prop_3_1_certB.2.trans hlt)

/-- **Lemma 3.2 (Cert A, `0.48956 n`, `beta = 1/2`):**
for all sufficiently large moduli `Q`, BOTH finite-circle moments are strictly `< 2^(51833 /
100000)`. -/
theorem boxcar10_finite_circle_lemma_3_2_certA :
    ∃ Q₀ : ℕ, 0 < Q₀ ∧ ∀ Q : ℕ, Q₀ ≤ Q → ∀ [NeZero Q],
      (∑ x : ZMod Q, boxcarM2 (angQ Q x) *
        (2 : ℝ) ^ ((833 / 100 : ℝ) * ((2886 / 100000 : ℝ) - finU Q x))) / (Q : ℝ) <
        (2 : ℝ) ^ (51833 / 100000 : ℝ) ∧
      (∑ x : ZMod Q, boxcarM2 (angQ Q x) *
        (2 : ℝ) ^ ((814 / 100 : ℝ) * ((481 / 7678 : ℝ) * finV Q x - finU Q x))) / (Q : ℝ) <
        (2 : ℝ) ^ (51833 / 100000 : ℝ) ∧
      (∀ x : ZMod Q, 0 ≤ finD Q x ∧ 0 ≤ finD Q x - finA Q x ∧ 0 ≤ finD Q x - finE Q x ∧ 0 ≤
        finV Q x) := by
  have hlt : (2 : ℝ) ^ (51828 / 100000 : ℝ) < (2 : ℝ) ^ (51833 / 100000 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  exact boxcar10_finite_circle_convergence
    (boxcar10_prop_3_1_certA.1.trans hlt) (boxcar10_prop_3_1_certA.2.trans hlt)


end Papers.subset_sum_product_0488
