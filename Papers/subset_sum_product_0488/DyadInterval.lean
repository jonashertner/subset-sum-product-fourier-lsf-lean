module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kernel-Checked Fixed-Scale Dyadic Interval Arithmetic (`S = 2^36`)

This module implements a fast, pure-`Int`, outward-rounded dyadic interval arithmetic engine
at fixed scale `S = 2^36 = 68719476736`, with 100% kernel-proved soundness against `Real`
(ZERO `sorry`, ZERO `axiom`, ZERO `native_decide`):
- Exact constants: `dPi` (from `Real.pi_gt_d20` / `Real.pi_lt_d20`) and `dLn2` (from
  `Real.log_two_near_10`).
- Ring & division ops: `dOfRat`, `dAdd`, `dSub`, `dNeg`, `dScaleNat`, `dDivNat`, `dMul`,
  `dInv`, `dDiv`, `dAbsHi`.
- Certified transcendentals:
  - `dExpPt` / `dExp` / `dPow2`: range reduction by halving + degree-12 Taylor polynomial
    verified via `Real.exp_bound`.
  - `dCosPt` / `dCosQuarter`: alternating Taylor polynomial verified via elementary derivative
    induction (`C_{2m+1}(x) <= cos x <= C_{2m}(x)` for all `x >= 0`).
  - `dLogPt` / `dLog` / `dLog2`: dyadic scaling into `[3/4, 3/2]` + degree-19 arctanh series
    verified via Mean Value Theorem on `log((1 + t)/(1 - t))`.
  - `dSqrtUb`: exact upper bound on `Real.sqrt` certified by squaring.
-/

@[expose] public section

namespace Papers.subset_sum_product_0488

open scoped BigOperators

/-- Scale exponent `36` (`2^36 = 68719476736`, precision `~1.45e-11`). -/
def DBITS : ℕ := 36

/-- Integer scale `2^36 = 68719476736`. -/
def DSCALE : ℤ := 68719476736

lemma dscale_eq_pow : (DSCALE : ℝ) = (2 : ℝ) ^ DBITS := by
  norm_num [DSCALE, DBITS]

lemma dscale_pos : (0 : ℝ) < (DSCALE : ℝ) := by
  norm_num [DSCALE]

/-- Closed dyadic interval `[lo / 2^36, hi / 2^36]`. -/
structure Dyad where
  /-- Scaled lower endpoint `lo` representing `lo / 2^36`. -/
  lo : ℤ
  /-- Scaled upper endpoint `hi` representing `hi / 2^36`. -/
  hi : ℤ
  deriving DecidableEq, Repr

/-- Semantic membership: `x in [I.lo / 2^36, I.hi / 2^36]`. -/
def Dyad.Mem (I : Dyad) (x : ℝ) : Prop :=
  (I.lo : ℝ) / (DSCALE : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ) / (DSCALE : ℝ)

/-- Inclusion check between two dyadic intervals. -/
def Dyad.subEq (I J : Dyad) : Bool :=
  decide (J.lo ≤ I.lo ∧ I.hi ≤ J.hi)

lemma Dyad.mem_of_subEq {I J : Dyad} {x : ℝ} (hI : I.Mem x) (hsub : I.subEq J = true) :
    J.Mem x := by
  have h : J.lo ≤ I.lo ∧ I.hi ≤ J.hi := of_decide_eq_true hsub
  have h1 : (J.lo : ℝ) ≤ (I.lo : ℝ) := Int.cast_le.mpr h.1
  have h2 : (I.hi : ℝ) ≤ (J.hi : ℝ) := Int.cast_le.mpr h.2
  exact ⟨(div_le_div_of_nonneg_right h1 dscale_pos.le).trans hI.1,
         hI.2.trans (div_le_div_of_nonneg_right h2 dscale_pos.le)⟩

/-! ### Part 1: Outward-Rounded Euclidean Division Helpers -/

/-- Exact floor division `floor(a / b)` for `b > 0`. -/
def fdiv (a b : ℤ) : ℤ := a / b

/-- Exact ceiling division `ceil(a / b)` for `b > 0`. -/
def cdiv (a b : ℤ) : ℤ := -((-a) / b)

lemma fdiv_le_real {a b : ℤ} (hb : 0 < b) : ((fdiv a b : ℤ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  rw [le_div_iff₀ hbR]
  have hmul : (a / b) * b ≤ a := by
    have hrem := Int.emod_nonneg a hb.ne'
    have hdiv := Int.mul_ediv_add_emod a b
    linarith
  have hR : (((a / b) * b : ℤ) : ℝ) ≤ (a : ℝ) := Int.cast_le.mpr hmul
  push_cast at hR
  simpa [fdiv] using hR

lemma real_le_cdiv {a b : ℤ} (hb : 0 < b) : (a : ℝ) / (b : ℝ) ≤ ((cdiv a b : ℤ) : ℝ) := by
  have h := fdiv_le_real (a := -a) hb
  unfold cdiv
  unfold fdiv at h
  push_cast at h ⊢
  rw [neg_div] at h
  linarith

/-! ### Part 2: Basic Interval Operations & Soundness -/

/-- Dyadic interval `[0, 0]`. -/
def dZero : Dyad := ⟨0, 0⟩
/-- Dyadic interval `[1, 1]`. -/
def dOne : Dyad := ⟨DSCALE, DSCALE⟩
/-- Exact dyadic interval for integer `k`. -/
def dOfInt (k : ℤ) : Dyad := ⟨k * DSCALE, k * DSCALE⟩

/-- Outward-rounded dyadic interval enclosing `p / q`. -/
def dOfRat (p : ℤ) (q : ℕ) : Dyad :=
  ⟨fdiv (p * DSCALE) (q : ℤ), cdiv (p * DSCALE) (q : ℤ)⟩

/-- Interval addition `I + J`. -/
def dAdd (I J : Dyad) : Dyad := ⟨I.lo + J.lo, I.hi + J.hi⟩
/-- Interval subtraction `I - J`. -/
def dSub (I J : Dyad) : Dyad := ⟨I.lo - J.hi, I.hi - J.lo⟩
/-- Interval negation `-I`. -/
def dNeg (I : Dyad) : Dyad := ⟨-I.hi, -I.lo⟩
/-- Exact integer scaling `k * I`. -/
def dScaleInt (k : ℤ) (I : Dyad) : Dyad :=
  if 0 ≤ k then ⟨k * I.lo, k * I.hi⟩ else ⟨k * I.hi, k * I.lo⟩
/-- Outward-rounded division of interval `I` by positive natural `n`. -/
def dDivNat (I : Dyad) (n : ℕ) : Dyad :=
  ⟨fdiv I.lo (n : ℤ), cdiv I.hi (n : ℤ)⟩
/-- Symmetric outward widening of `I` by `u` scaled units. -/
def dWiden (I : Dyad) (u : ℤ) : Dyad := ⟨I.lo - u, I.hi + u⟩

/-- Outward-rounded interval multiplication `I * J`. -/
def dMul (I J : Dyad) : Dyad :=
  let p1 := I.lo * J.lo
  let p2 := I.lo * J.hi
  let p3 := I.hi * J.lo
  let p4 := I.hi * J.hi
  let mn := min (min p1 p2) (min p3 p4)
  let mx := max (max p1 p2) (max p3 p4)
  ⟨fdiv mn DSCALE, cdiv mx DSCALE⟩

/-- Outward-rounded interval reciprocal `1 / I` (for positive `I`). -/
def dInv (I : Dyad) : Dyad :=
  ⟨fdiv (DSCALE * DSCALE) I.hi, cdiv (DSCALE * DSCALE) I.lo⟩

/-- Outward-rounded interval quotient `I / J`. -/
def dDiv (I J : Dyad) : Dyad := dMul I (dInv J)

/-- Scaled integer upper bound on `|x|` for `x ∈ I`. -/
def dAbsHi (I : Dyad) : ℤ := max (|I.lo|) (|I.hi|)

lemma dZero_mem : dZero.Mem 0 := by simp [Dyad.Mem, dZero]

lemma dOne_mem : dOne.Mem 1 := by
  simp [Dyad.Mem, dOne, div_self dscale_pos.ne']

lemma dOfInt_mem (k : ℤ) : (dOfInt k).Mem (k : ℝ) := by
  unfold Dyad.Mem dOfInt
  push_cast
  rw [mul_div_cancel_right₀ _ dscale_pos.ne']
  exact ⟨le_rfl, le_rfl⟩

lemma dOfRat_mem (p : ℤ) {q : ℕ} (hq : 0 < q) : (dOfRat p q).Mem ((p : ℝ) / (q : ℝ)) := by
  have hqZ : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr hq
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have h1 := fdiv_le_real (a := p * DSCALE) hqZ
  have h2 := real_le_cdiv (a := p * DSCALE) hqZ
  unfold Dyad.Mem dOfRat
  push_cast at h1 h2 ⊢
  constructor
  · rw [div_le_iff₀ dscale_pos]
    calc
      ((fdiv (p * DSCALE) (q : ℤ) : ℤ) : ℝ) ≤ (p : ℝ) * (DSCALE : ℝ) / (q : ℝ) := h1
      _ = (p : ℝ) / (q : ℝ) * (DSCALE : ℝ) := by ring
  · rw [le_div_iff₀ dscale_pos]
    calc
      (p : ℝ) / (q : ℝ) * (DSCALE : ℝ) = (p : ℝ) * (DSCALE : ℝ) / (q : ℝ) := by ring
      _ ≤ ((cdiv (p * DSCALE) (q : ℤ) : ℤ) : ℝ) := h2

lemma dAdd_mem {I J : Dyad} {x y : ℝ} (hI : I.Mem x) (hJ : J.Mem y) :
    (dAdd I J).Mem (x + y) := by
  unfold Dyad.Mem dAdd at *
  push_cast
  rw [add_div, add_div]
  exact ⟨add_le_add hI.1 hJ.1, add_le_add hI.2 hJ.2⟩

lemma dSub_mem {I J : Dyad} {x y : ℝ} (hI : I.Mem x) (hJ : J.Mem y) :
    (dSub I J).Mem (x - y) := by
  unfold Dyad.Mem dSub at *
  push_cast
  rw [sub_div, sub_div]
  exact ⟨sub_le_sub hI.1 hJ.2, sub_le_sub hI.2 hJ.1⟩

lemma dNeg_mem {I : Dyad} {x : ℝ} (hI : I.Mem x) : (dNeg I).Mem (-x) := by
  unfold Dyad.Mem dNeg at *
  push_cast
  rw [neg_div, neg_div]
  exact ⟨neg_le_neg hI.2, neg_le_neg hI.1⟩

lemma dScaleInt_mem (k : ℤ) {I : Dyad} {x : ℝ} (hI : I.Mem x) :
    (dScaleInt k I).Mem ((k : ℝ) * x) := by
  unfold Dyad.Mem dScaleInt at *
  split_ifs with hk
  · have hkR : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    push_cast
    rw [mul_div_assoc, mul_div_assoc]
    exact ⟨mul_le_mul_of_nonneg_left hI.1 hkR, mul_le_mul_of_nonneg_left hI.2 hkR⟩
  · have hkR : (k : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hk)
    push_cast
    rw [mul_div_assoc, mul_div_assoc]
    exact ⟨mul_le_mul_of_nonpos_left hI.2 hkR, mul_le_mul_of_nonpos_left hI.1 hkR⟩

lemma dDivNat_mem {I : Dyad} {x : ℝ} (hI : I.Mem x) {n : ℕ} (hn : 0 < n) :
    (dDivNat I n).Mem (x / (n : ℝ)) := by
  have hnZ : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1 := fdiv_le_real (a := I.lo) hnZ
  have h2 := real_le_cdiv (a := I.hi) hnZ
  unfold Dyad.Mem dDivNat at *
  push_cast at h1 h2 ⊢
  constructor
  · calc
      ((fdiv I.lo (n : ℤ) : ℤ) : ℝ) / (DSCALE : ℝ)
          ≤ ((I.lo : ℝ) / (n : ℝ)) / (DSCALE : ℝ) := div_le_div_of_nonneg_right h1 dscale_pos.le
      _ = ((I.lo : ℝ) / (DSCALE : ℝ)) / (n : ℝ) := by ring
      _ ≤ x / (n : ℝ) := div_le_div_of_nonneg_right hI.1 hnR.le
  · calc
      x / (n : ℝ) ≤ ((I.hi : ℝ) / (DSCALE : ℝ)) / (n : ℝ) :=
          div_le_div_of_nonneg_right hI.2 hnR.le
      _ = ((I.hi : ℝ) / (n : ℝ)) / (DSCALE : ℝ) := by ring
      _ ≤ ((cdiv I.hi (n : ℤ) : ℤ) : ℝ) / (DSCALE : ℝ) :=
          div_le_div_of_nonneg_right h2 dscale_pos.le

lemma dWiden_mem {I : Dyad} {x y : ℝ} {u : ℤ} (hI : I.Mem x)
    (hdiff : |y - x| ≤ (u : ℝ) / (DSCALE : ℝ)) :
    (dWiden I u).Mem y := by
  have habs := abs_le.mp hdiff
  unfold Dyad.Mem dWiden at *
  push_cast
  rw [sub_div, add_div]
  constructor <;> linarith [hI.1, hI.2, habs.1, habs.2]

lemma dMul_mem {I J : Dyad} {x y : ℝ} (hI : I.Mem x) (hJ : J.Mem y) :
    (dMul I J).Mem (x * y) := by
  set S : ℝ := (DSCALE : ℝ)
  have hS : 0 < S := dscale_pos
  have hS2 : 0 < S * S := mul_pos hS hS
  have hx1 : (I.lo : ℝ) ≤ x * S := (div_le_iff₀ hS).mp hI.1
  have hx2 : x * S ≤ (I.hi : ℝ) := (le_div_iff₀ hS).mp hI.2
  have hy1 : (J.lo : ℝ) ≤ y * S := (div_le_iff₀ hS).mp hJ.1
  have hy2 : y * S ≤ (J.hi : ℝ) := (le_div_iff₀ hS).mp hJ.2
  set a := (I.lo : ℝ); set b := (I.hi : ℝ); set c := (J.lo : ℝ); set d := (J.hi : ℝ)
  set X := x * S; set Y := y * S
  -- Bilinear extremum: `X * Y` lies between the min and max of `{a*c, a*d, b*c, b*d}`:
  have hlo : min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ X * Y := by
    by_cases hX : 0 ≤ X
    · have h1 : X * c ≤ X * Y := mul_le_mul_of_nonneg_left hy1 hX
      by_cases hc : 0 ≤ c
      · exact ((min_le_left _ _).trans (min_le_left _ _)).trans
          ((mul_le_mul_of_nonneg_right hx1 hc).trans h1)
      · exact ((min_le_right _ _).trans (min_le_left _ _)).trans
          ((mul_le_mul_of_nonpos_right hx2 (le_of_not_ge hc)).trans h1)
    · have h1 : X * d ≤ X * Y := mul_le_mul_of_nonpos_left hy2 (le_of_not_ge hX)
      by_cases hd : 0 ≤ d
      · exact ((min_le_left _ _).trans (min_le_right _ _)).trans
          ((mul_le_mul_of_nonneg_right hx1 hd).trans h1)
      · exact ((min_le_right _ _).trans (min_le_right _ _)).trans
          ((mul_le_mul_of_nonpos_right hx2 (le_of_not_ge hd)).trans h1)
  have hhi : X * Y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
    by_cases hX : 0 ≤ X
    · have h1 : X * Y ≤ X * d := mul_le_mul_of_nonneg_left hy2 hX
      by_cases hd : 0 ≤ d
      · exact h1.trans ((mul_le_mul_of_nonneg_right hx2 hd).trans
          ((le_max_right _ _).trans (le_max_right _ _)))
      · exact h1.trans ((mul_le_mul_of_nonpos_right hx1 (le_of_not_ge hd)).trans
          ((le_max_right _ _).trans (le_max_left _ _)))
    · have h1 : X * Y ≤ X * c := mul_le_mul_of_nonpos_left hy1 (le_of_not_ge hX)
      by_cases hc : 0 ≤ c
      · exact h1.trans ((mul_le_mul_of_nonneg_right hx2 hc).trans
          ((le_max_left _ _).trans (le_max_right _ _)))
      · exact h1.trans ((mul_le_mul_of_nonpos_right hx1 (le_of_not_ge hc)).trans
          ((le_max_left _ _).trans (le_max_left _ _)))
  have hDS_pos : (0 : ℤ) < DSCALE := by decide
  have hfd := fdiv_le_real (a := min (min (I.lo * J.lo) (I.lo * J.hi))
    (min (I.hi * J.lo) (I.hi * J.hi))) hDS_pos
  have hcd := real_le_cdiv (a := max (max (I.lo * J.lo) (I.lo * J.hi))
    (max (I.hi * J.lo) (I.hi * J.hi))) hDS_pos
  unfold Dyad.Mem dMul
  constructor
  · calc
      ((fdiv (min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi)))
          DSCALE : ℤ) : ℝ) / S
          ≤ (min (min (a * c) (a * d)) (min (b * c) (b * d)) / S) / S := by
            refine div_le_div_of_nonneg_right ?_ hS.le
            have hcast : ((min (min (I.lo * J.lo) (I.lo * J.hi))
                (min (I.hi * J.lo) (I.hi * J.hi)) : ℤ) : ℝ) =
                min (min (a * c) (a * d)) (min (b * c) (b * d)) := by
              push_cast; rfl
            rw [← hcast]; exact hfd
      _ ≤ (X * Y / S) / S :=
            div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hlo hS.le) hS.le
      _ = x * y := by dsimp only [X, Y]; field_simp [hS.ne']
  · calc
      x * y = (X * Y / S) / S := by dsimp only [X, Y]; field_simp [hS.ne']
      _ ≤ (max (max (a * c) (a * d)) (max (b * c) (b * d)) / S) / S :=
            div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hhi hS.le) hS.le
      _ ≤ ((cdiv (max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi)))
          DSCALE : ℤ) : ℝ) / S := by
            refine div_le_div_of_nonneg_right ?_ hS.le
            have hcast : ((max (max (I.lo * J.lo) (I.lo * J.hi))
                (max (I.hi * J.lo) (I.hi * J.hi)) : ℤ) : ℝ) =
                max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
              push_cast; rfl
            rw [← hcast]; exact hcd

lemma dInv_mem {I : Dyad} {x : ℝ} (hI : I.Mem x) (hpos : 0 < I.lo) :
    (dInv I).Mem (x⁻¹) := by
  have hloR : (0 : ℝ) < (I.lo : ℝ) := Int.cast_pos.mpr hpos
  have hle : I.lo ≤ I.hi := by
    have h1 : (I.lo : ℝ) / (DSCALE : ℝ) ≤ (I.hi : ℝ) / (DSCALE : ℝ) := hI.1.trans hI.2
    have h2 : (I.lo : ℝ) ≤ (I.hi : ℝ) := (div_le_div_iff_of_pos_right dscale_pos).mp h1
    exact Int.cast_le.mp h2
  have hhi_pos : 0 < I.hi := lt_of_lt_of_le hpos hle
  have hhiR : (0 : ℝ) < (I.hi : ℝ) := Int.cast_pos.mpr hhi_pos
  have hx_pos : 0 < x := lt_of_lt_of_le (div_pos hloR dscale_pos) hI.1
  have h1 := fdiv_le_real (a := DSCALE * DSCALE) hhi_pos
  have h2 := real_le_cdiv (a := DSCALE * DSCALE) hpos
  unfold Dyad.Mem dInv
  push_cast at h1 h2 ⊢
  constructor
  · calc
      ((fdiv (DSCALE * DSCALE) I.hi : ℤ) : ℝ) / (DSCALE : ℝ)
          ≤ ((DSCALE : ℝ) * (DSCALE : ℝ) / (I.hi : ℝ)) / (DSCALE : ℝ) :=
            div_le_div_of_nonneg_right h1 dscale_pos.le
      _ = ((I.hi : ℝ) / (DSCALE : ℝ))⁻¹ := by field_simp [dscale_pos.ne', hhiR.ne']
      _ ≤ x⁻¹ := inv_anti₀ hx_pos hI.2
  · calc
      x⁻¹ ≤ ((I.lo : ℝ) / (DSCALE : ℝ))⁻¹ := inv_anti₀ (div_pos hloR dscale_pos) hI.1
      _ = ((DSCALE : ℝ) * (DSCALE : ℝ) / (I.lo : ℝ)) / (DSCALE : ℝ) := by
            field_simp [dscale_pos.ne', hloR.ne']
      _ ≤ ((cdiv (DSCALE * DSCALE) I.lo : ℤ) : ℝ) / (DSCALE : ℝ) :=
            div_le_div_of_nonneg_right h2 dscale_pos.le

lemma dDiv_mem {I J : Dyad} {x y : ℝ} (hI : I.Mem x) (hJ : J.Mem y) (hpos : 0 < J.lo) :
    (dDiv I J).Mem (x / y) := by
  rw [div_eq_mul_inv]
  exact dMul_mem hI (dInv_mem hJ hpos)

lemma dAbsHi_ge {I : Dyad} {x : ℝ} (hI : I.Mem x) :
    |x| ≤ (dAbsHi I : ℝ) / (DSCALE : ℝ) := by
  unfold dAbsHi
  rw [abs_le]
  have hlo : -(|(I.lo : ℝ)|) ≤ (I.lo : ℝ) := neg_abs_le (I.lo : ℝ)
  have hhi : (I.hi : ℝ) ≤ |(I.hi : ℝ)| := le_abs_self (I.hi : ℝ)
  have hm1 : |(I.lo : ℝ)| ≤ ((max |I.lo| |I.hi| : ℤ) : ℝ) := by
    rw [← Int.cast_abs]
    exact_mod_cast le_max_left |I.lo| |I.hi|
  have hm2 : |(I.hi : ℝ)| ≤ ((max |I.lo| |I.hi| : ℤ) : ℝ) := by
    rw [← Int.cast_abs]
    exact_mod_cast le_max_right |I.lo| |I.hi|
  have h1 : -(((max |I.lo| |I.hi| : ℤ) : ℝ) / (DSCALE : ℝ)) ≤ (I.lo : ℝ) / (DSCALE : ℝ) := by
    rw [← neg_div]
    exact div_le_div_of_nonneg_right (by linarith) dscale_pos.le
  have h2 : (I.hi : ℝ) / (DSCALE : ℝ) ≤ ((max |I.lo| |I.hi| : ℤ) : ℝ) / (DSCALE : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) dscale_pos.le
  constructor <;> linarith [hI.1, hI.2]

/-! ### Part 3: Certified Constants `dPi` and `dLn2` -/

/-- Certified 36-bit dyadic enclosure of `pi`. -/
def dPi : Dyad := ⟨215888603272, 215888603273⟩

theorem dPi_mem : dPi.Mem Real.pi := by
  have hlo := Real.pi_gt_d20
  have hhi := Real.pi_lt_d20
  unfold Dyad.Mem dPi DSCALE
  constructor <;> norm_num at hlo hhi ⊢ <;> linarith

/-- Certified 36-bit dyadic enclosure of `ln 2` (from Mathlib's `Real.log_two_near_10`). -/
def dLn2 : Dyad := ⟨47632711542, 47632711557⟩

theorem dLn2_mem : dLn2.Mem (Real.log 2) := by
  have h := abs_le.mp Real.log_two_near_10
  unfold Dyad.Mem dLn2 DSCALE
  constructor <;> norm_num at h ⊢ <;> linarith

/-! ### Part 4: Certified `dExp` and `dPow2` via `Real.exp_bound` -/

/-- Horner evaluation of `sum_{m=0}^{12} r^m / m!` in `Dyad` arithmetic. -/
def dExpPoly12 (r : Dyad) : Dyad :=
  let s12 := dAdd dOne (dDivNat (dMul r dOne) 12)
  let s11 := dAdd dOne (dDivNat (dMul r s12) 11)
  let s10 := dAdd dOne (dDivNat (dMul r s11) 10)
  let s9  := dAdd dOne (dDivNat (dMul r s10) 9)
  let s8  := dAdd dOne (dDivNat (dMul r s9) 8)
  let s7  := dAdd dOne (dDivNat (dMul r s8) 7)
  let s6  := dAdd dOne (dDivNat (dMul r s7) 6)
  let s5  := dAdd dOne (dDivNat (dMul r s6) 5)
  let s4  := dAdd dOne (dDivNat (dMul r s5) 4)
  let s3  := dAdd dOne (dDivNat (dMul r s4) 3)
  let s2  := dAdd dOne (dDivNat (dMul r s3) 2)
  dAdd dOne (dDivNat (dMul r s2) 1)

lemma dExpPoly12_mem {r : Dyad} {t : ℝ} (hr : r.Mem t) :
    (dExpPoly12 r).Mem (∑ m ∈ Finset.range 13, t ^ m / (Nat.factorial m : ℝ)) := by
  have hhorner :
      ∑ m ∈ Finset.range 13, t ^ m / (Nat.factorial m : ℝ) =
      1 + (t * (1 + (t * (1 + (t * (1 + (t * (1 + (t * (1 + (t * (1 +
        (t * (1 + (t * (1 + (t * (1 + (t * (1 + (t * (1 + t * 1 / ((12 : ℕ) : ℝ))) /
        ((11 : ℕ) : ℝ))) / ((10 : ℕ) : ℝ))) / ((9 : ℕ) : ℝ))) / ((8 : ℕ) : ℝ))) /
        ((7 : ℕ) : ℝ))) / ((6 : ℕ) : ℝ))) / ((5 : ℕ) : ℝ))) / ((4 : ℕ) : ℝ))) /
        ((3 : ℕ) : ℝ))) / ((2 : ℕ) : ℝ))) / ((1 : ℕ) : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
    ring
  rw [hhorner]
  unfold dExpPoly12
  refine dAdd_mem dOne_mem (dDivNat_mem (n := 1) (dMul_mem hr ?_) (by norm_num))
  refine dAdd_mem dOne_mem (dDivNat_mem (n := 2) (dMul_mem hr ?_) (by norm_num))
  refine dAdd_mem dOne_mem (dDivNat_mem (n := 3) (dMul_mem hr ?_) (by norm_num))
  refine dAdd_mem dOne_mem (dDivNat_mem (n := 4) (dMul_mem hr ?_) (by norm_num))
  refine dAdd_mem dOne_mem (dDivNat_mem (n := 5) (dMul_mem hr ?_) (by norm_num))
  refine dAdd_mem dOne_mem (dDivNat_mem (n := 6) (dMul_mem hr ?_) (by norm_num))
  refine dAdd_mem dOne_mem (dDivNat_mem (n := 7) (dMul_mem hr ?_) (by norm_num))
  refine dAdd_mem dOne_mem (dDivNat_mem (n := 8) (dMul_mem hr ?_) (by norm_num))
  refine dAdd_mem dOne_mem (dDivNat_mem (n := 9) (dMul_mem hr ?_) (by norm_num))
  refine dAdd_mem dOne_mem (dDivNat_mem (n := 10) (dMul_mem hr ?_) (by norm_num))
  refine dAdd_mem dOne_mem (dDivNat_mem (n := 11) (dMul_mem hr ?_) (by norm_num))
  exact dAdd_mem dOne_mem (dDivNat_mem (n := 12) (dMul_mem hr dOne_mem) (by norm_num))

/-- Certified `exp(t)` for `|t| <= 1/4` with `+-1` ulp remainder enclosure. -/
def dExpSmall (r : Dyad) : Dyad := dWiden (dExpPoly12 r) 1

lemma dExpSmall_mem {r : Dyad} {t : ℝ} (hr : r.Mem t) (ht : |t| ≤ 1 / 4) :
    (dExpSmall r).Mem (Real.exp t) := by
  have hpoly := dExpPoly12_mem hr
  have h1 : |t| ≤ 1 := by linarith
  have hbd := Real.exp_bound h1 (n := 13) (by norm_num)
  have hpow : |t| ^ 13 ≤ (1 / 4 : ℝ) ^ 13 := pow_le_pow_left₀ (abs_nonneg t) ht 13
  have hrem : |Real.exp t - ∑ m ∈ Finset.range 13, t ^ m / (Nat.factorial m : ℝ)| ≤
      (1 : ℝ) / (DSCALE : ℝ) := by
    refine hbd.trans ?_
    have hcoeff : ((13 : ℕ).succ : ℝ) / ((Nat.factorial 13 : ℝ) * (13 : ℝ)) ≥ 0 := by positivity
    calc
      |t| ^ 13 * (((13 : ℕ).succ : ℝ) / ((Nat.factorial 13 : ℝ) * (13 : ℝ)))
          ≤ (1 / 4 : ℝ) ^ 13 * (((13 : ℕ).succ : ℝ) / ((Nat.factorial 13 : ℝ) * (13 : ℝ))) :=
            mul_le_mul_of_nonneg_right hpow hcoeff
      _ ≤ (1 : ℝ) / (DSCALE : ℝ) := by
            norm_num [DSCALE, Nat.factorial]
  exact dWiden_mem hpoly (by simpa using hrem)

/-- Square a dyadic interval `k` times (`I -> I^(2^k)`). -/
def dSquarePow : ℕ → Dyad → Dyad
  | 0, I => I
  | k + 1, I => dSquarePow k (dMul I I)

lemma dSquarePow_mem (k : ℕ) : ∀ {I : Dyad} {x : ℝ}, I.Mem x →
    (dSquarePow k I).Mem (x ^ (2 ^ k)) := by
  induction k with
  | zero => intro I x hI; simpa [dSquarePow] using hI
  | succ k ih =>
    intro I x hI
    have hsq : (dMul I I).Mem (x * x) := dMul_mem hI hI
    have hpow : (x * x) ^ (2 ^ k) = x ^ (2 ^ (k + 1)) := by
      rw [← sq, ← pow_mul, pow_succ']
    simpa [dSquarePow, hpow] using ih hsq

/-- Certified `exp(x)` on a point `x / 2^36` using `halves` halvings (`|x| <= 2^halves / 4`). -/
def dExpPt (halves : ℕ) (x : ℤ) : Dyad :=
  let p2 : ℕ := 2 ^ halves
  let r : Dyad := dDivNat ⟨x, x⟩ p2
  dSquarePow halves (dExpSmall r)

lemma dExpPt_mem {halves : ℕ} {x : ℤ}
    (hx : |x| * 4 ≤ (2 ^ halves : ℤ) * DSCALE) :
    (dExpPt halves x).Mem (Real.exp ((x : ℝ) / (DSCALE : ℝ))) := by
  have hp2_pos : 0 < 2 ^ halves := by positivity
  have hr : (dDivNat ⟨x, x⟩ (2 ^ halves)).Mem (((x : ℝ) / (DSCALE : ℝ)) / ((2 ^ halves : ℕ) : ℝ)) :=
    dDivNat_mem ⟨le_rfl, le_rfl⟩ hp2_pos
  have hsmall : |((x : ℝ) / (DSCALE : ℝ)) / ((2 ^ halves : ℕ) : ℝ)| ≤ 1 / 4 := by
    have hp2R : (0 : ℝ) < ((2 ^ halves : ℕ) : ℝ) := Nat.cast_pos.mpr hp2_pos
    rw [abs_div, abs_div, abs_of_pos dscale_pos, abs_of_pos hp2R, div_div,
      div_le_div_iff₀ (mul_pos dscale_pos hp2R) (by norm_num)]
    have hxR : (|x| : ℝ) * 4 ≤ ((2 ^ halves : ℤ) : ℝ) * (DSCALE : ℝ) := by exact_mod_cast hx
    have habs_cast : (|x| : ℝ) = |(x : ℝ)| := by simp
    rw [habs_cast] at hxR
    push_cast at hxR ⊢
    linarith
  have hstep := dSquarePow_mem halves (dExpSmall_mem hr hsmall)
  have hexp_eq : (Real.exp (((x : ℝ) / (DSCALE : ℝ)) / ((2 ^ halves : ℕ) : ℝ))) ^ (2 ^ halves) =
      Real.exp ((x : ℝ) / (DSCALE : ℝ)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    have hp2R : ((2 ^ halves : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp2_pos.ne'
    field_simp [hp2R]
  rw [hexp_eq] at hstep
  exact hstep

/-- Certified `exp` on an interval `I`, via monotonicity of `Real.exp`. -/
def dExp (halves : ℕ) (I : Dyad) : Dyad :=
  ⟨(dExpPt halves I.lo).lo, (dExpPt halves I.hi).hi⟩

lemma dExp_mem {halves : ℕ} {I : Dyad} {x : ℝ} (hI : I.Mem x)
    (hlo : |I.lo| * 4 ≤ (2 ^ halves : ℤ) * DSCALE)
    (hhi : |I.hi| * 4 ≤ (2 ^ halves : ℤ) * DSCALE) :
    (dExp halves I).Mem (Real.exp x) := by
  have h1 := dExpPt_mem hlo
  have h2 := dExpPt_mem hhi
  exact ⟨h1.1.trans (Real.exp_le_exp.mpr hI.1), (Real.exp_le_exp.mpr hI.2).trans h2.2⟩

/-- Certified `2^x = exp(x * ln 2)` on an interval `I`. -/
def dPow2 (halves : ℕ) (I : Dyad) : Dyad := dExp halves (dMul I dLn2)

lemma dPow2_mem {halves : ℕ} {I : Dyad} {x : ℝ} (hI : I.Mem x)
    (hlo : |(dMul I dLn2).lo| * 4 ≤ (2 ^ halves : ℤ) * DSCALE)
    (hhi : |(dMul I dLn2).hi| * 4 ≤ (2 ^ halves : ℤ) * DSCALE) :
    (dPow2 halves I).Mem ((2 : ℝ) ^ x) := by
  have hprod : (dMul I dLn2).Mem (x * Real.log 2) := dMul_mem hI dLn2_mem
  have hrpow : (2 : ℝ) ^ x = Real.exp (x * Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
  rw [hrpow]
  exact dExp_mem hprod hlo hhi

/-- Certified `cosh(x) = (exp(x) + exp(-x)) / 2`. -/
def dCosh (halves : ℕ) (I : Dyad) : Dyad :=
  dDivNat (dAdd (dExp halves I) (dExp halves (dNeg I))) 2

lemma dCosh_mem {halves : ℕ} {I : Dyad} {x : ℝ} (hI : I.Mem x)
    (hlo : |I.lo| * 4 ≤ (2 ^ halves : ℤ) * DSCALE)
    (hhi : |I.hi| * 4 ≤ (2 ^ halves : ℤ) * DSCALE) :
    (dCosh halves I).Mem (Real.cosh x) := by
  rw [Real.cosh_eq]
  have h1 := dExp_mem hI hlo hhi
  have h2 := dExp_mem (dNeg_mem hI) (by simpa [dNeg] using hhi) (by simpa [dNeg] using hlo)
  have h3 := dDivNat_mem (n := 2) (dAdd_mem h1 h2) (by norm_num)
  simpa [dCosh] using h3

/-! ### Part 5: Certified `dCos` via Elementary Alternating Taylor Induction -/

/-- Alternating cosine partial sum `C_m(x) = sum_{k=0}^m (-1)^k x^(2k) / (2k)!`. -/
noncomputable def cosPoly (m : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * x ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)

/-- Alternating sine partial sum `S_m(x) = sum_{k=0}^m (-1)^k x^(2k+1) / (2k+1)!`. -/
noncomputable def sinPoly (m : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * x ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ)

lemma hasDerivAt_sinPoly (m : ℕ) (x : ℝ) :
    HasDerivAt (sinPoly m) (cosPoly m x) x := by
  unfold sinPoly cosPoly
  have hterm : ∀ k ∈ Finset.range (m + 1),
      HasDerivAt (fun t : ℝ => (-1 : ℝ) ^ k * t ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ))
        ((-1 : ℝ) ^ k * x ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)) x := by
    intro k _
    have hpow := (hasDerivAt_pow (2 * k + 1) x).const_mul ((-1 : ℝ) ^ k) |>.div_const
      (Nat.factorial (2 * k + 1) : ℝ)
    convert hpow using 1
    have hfac : (Nat.factorial (2 * k + 1) : ℝ) =
        ((2 * k + 1 : ℕ) : ℝ) * (Nat.factorial (2 * k) : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hne1 : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hne2 : (Nat.factorial (2 * k) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hfac, Nat.add_sub_cancel]
    field_simp [hne1, hne2]
  exact HasDerivAt.fun_sum hterm

lemma hasDerivAt_cosPoly_succ (m : ℕ) (x : ℝ) :
    HasDerivAt (cosPoly (m + 1)) (-sinPoly m x) x := by
  have hfun : cosPoly (m + 1) = fun t =>
      (∑ k ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ (k + 1) * t ^ (2 * (k + 1)) / (Nat.factorial (2 * (k + 1)) : ℝ)) + 1 := by
    funext t
    unfold cosPoly
    rw [Finset.sum_range_succ']
    norm_num
  rw [hfun]
  have hsum : HasDerivAt
      (fun t : ℝ => ∑ k ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ (k + 1) * t ^ (2 * (k + 1)) / (Nat.factorial (2 * (k + 1)) : ℝ))
      (-sinPoly m x) x := by
    unfold sinPoly
    rw [← Finset.sum_neg_distrib]
    refine HasDerivAt.fun_sum fun k _ => ?_
    have hpow := (hasDerivAt_pow (2 * (k + 1)) x).const_mul ((-1 : ℝ) ^ (k + 1)) |>.div_const
      (Nat.factorial (2 * (k + 1)) : ℝ)
    convert hpow using 1
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    have hfac : (Nat.factorial (2 * (k + 1)) : ℝ) =
        ((2 * (k + 1) : ℕ) : ℝ) * (Nat.factorial (2 * k + 1) : ℝ) := by
      rw [h2, Nat.factorial_succ]; push_cast; ring
    have hne1 : ((2 * (k + 1) : ℕ) : ℝ) ≠ 0 := by positivity
    have hne2 : (Nat.factorial (2 * k + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hfac, pow_succ]
    have hexp : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    rw [hexp]
    field_simp [hne1, hne2]
    ring
  exact hsum.add_const (1 : ℝ)

lemma sinPoly_zero (m : ℕ) : sinPoly m 0 = 0 := by
  unfold sinPoly
  refine Finset.sum_eq_zero fun k _ => ?_
  simp

lemma cosPoly_zero (m : ℕ) : cosPoly m 0 = 1 := by
  unfold cosPoly
  rw [Finset.sum_range_succ']
  have h0 : ∑ k ∈ Finset.range m,
      (-1 : ℝ) ^ (k + 1) * (0 : ℝ) ^ (2 * (k + 1)) / (Nat.factorial (2 * (k + 1)) : ℝ) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    have hne : 2 * (k + 1) ≠ 0 := by omega
    simp [zero_pow hne]
  rw [h0, zero_add]
  norm_num

/-- Helper: if `f(0) = 0` and `f'(t) >= 0` for all `t >= 0`, then `0 <= f(x)` for all `x >= 0`. -/
lemma nonneg_of_deriv_nonneg {f f' : ℝ → ℝ} (hf0 : f 0 = 0)
    (hd : ∀ t, HasDerivAt f (f' t) t) (hpos : ∀ t ≥ 0, 0 ≤ f' t) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Ici] at ht
        rw [(hd t).deriv]
        exact hpos t ht.le)
  have hle := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx hx
  rwa [hf0] at hle

/-- Elementary alternating bounds for `cos` and `sin` on `[0, infinity)`:
for all `m : Nat` and `x >= 0`,
`cosPoly (2*m + 1) x <= cos x <= cosPoly (2*m) x` and
`sinPoly (2*m + 1) x <= sin x <= sinPoly (2*m) x`. -/
theorem cos_sin_alternating_bounds (m : ℕ) :
    (∀ x ≥ 0, Real.cos x ≤ cosPoly (2 * m) x) ∧
    (∀ x ≥ 0, Real.sin x ≤ sinPoly (2 * m) x) ∧
    (∀ x ≥ 0, cosPoly (2 * m + 1) x ≤ Real.cos x) ∧
    (∀ x ≥ 0, sinPoly (2 * m + 1) x ≤ Real.sin x) := by
  induction m with
  | zero =>
    have h1 : ∀ x ≥ 0, Real.cos x ≤ cosPoly 0 x := fun x _ => by
      simpa [cosPoly] using Real.cos_le_one x
    have h2 : ∀ x ≥ 0, Real.sin x ≤ sinPoly 0 x := fun x hx => by
      have := nonneg_of_deriv_nonneg (f := fun t => sinPoly 0 t - Real.sin t)
        (by simp [sinPoly_zero])
        (fun t => (hasDerivAt_sinPoly 0 t).sub (Real.hasDerivAt_sin t))
        (fun t ht => sub_nonneg.mpr (h1 t ht)) hx
      linarith
    have h3 : ∀ x ≥ 0, cosPoly 1 x ≤ Real.cos x := fun x hx => by
      have := nonneg_of_deriv_nonneg (f := fun t => Real.cos t - cosPoly 1 t)
        (by simp [cosPoly_zero])
        (fun t => (Real.hasDerivAt_cos t).sub (hasDerivAt_cosPoly_succ 0 t))
        (fun t ht => by linarith [h2 t ht]) hx
      linarith
    have h4 : ∀ x ≥ 0, sinPoly 1 x ≤ Real.sin x := fun x hx => by
      have := nonneg_of_deriv_nonneg (f := fun t => Real.sin t - sinPoly 1 t)
        (by simp [sinPoly_zero])
        (fun t => (Real.hasDerivAt_sin t).sub (hasDerivAt_sinPoly 1 t))
        (fun t ht => sub_nonneg.mpr (h3 t ht)) hx
      linarith
    exact ⟨h1, h2, h3, h4⟩
  | succ m ih =>
    obtain ⟨_, _, _, hS_lo⟩ := ih
    have h1 : ∀ x ≥ 0, Real.cos x ≤ cosPoly (2 * (m + 1)) x := fun x hx => by
      have := nonneg_of_deriv_nonneg (f := fun t => cosPoly (2 * m + 2) t - Real.cos t)
        (by simp [cosPoly_zero])
        (fun t => (hasDerivAt_cosPoly_succ (2 * m + 1) t).sub (Real.hasDerivAt_cos t))
        (fun t ht => by linarith [hS_lo t ht]) hx
      simpa [show 2 * (m + 1) = 2 * m + 2 by omega] using sub_nonneg.mp this
    have h2 : ∀ x ≥ 0, Real.sin x ≤ sinPoly (2 * (m + 1)) x := fun x hx => by
      have := nonneg_of_deriv_nonneg (f := fun t => sinPoly (2 * (m + 1)) t - Real.sin t)
        (by simp [sinPoly_zero])
        (fun t => (hasDerivAt_sinPoly (2 * (m + 1)) t).sub (Real.hasDerivAt_sin t))
        (fun t ht => sub_nonneg.mpr (h1 t ht)) hx
      linarith
    have h3 : ∀ x ≥ 0, cosPoly (2 * (m + 1) + 1) x ≤ Real.cos x := fun x hx => by
      have := nonneg_of_deriv_nonneg (f := fun t => Real.cos t - cosPoly (2 * (m + 1) + 1) t)
        (by simp [cosPoly_zero])
        (fun t => (Real.hasDerivAt_cos t).sub (hasDerivAt_cosPoly_succ (2 * (m + 1)) t))
        (fun t ht => by linarith [h2 t ht]) hx
      linarith
    have h4 : ∀ x ≥ 0, sinPoly (2 * (m + 1) + 1) x ≤ Real.sin x := fun x hx => by
      have := nonneg_of_deriv_nonneg (f := fun t => Real.sin t - sinPoly (2 * (m + 1) + 1) t)
        (by simp [sinPoly_zero])
        (fun t => (Real.hasDerivAt_sin t).sub (hasDerivAt_sinPoly (2 * (m + 1) + 1) t))
        (fun t ht => sub_nonneg.mpr (h3 t ht)) hx
      linarith
    exact ⟨h1, h2, h3, h4⟩

/-- Certified `cos(x / 2^36)` on `[0, 2]` via Horner evaluation of `cosPoly 8` plus `+-1` ulp. -/
def dCosPt (x : ℤ) : Dyad :=
  let x2 := dMul ⟨x, x⟩ ⟨x, x⟩
  let s8 := dSub dOne (dDivNat (dMul x2 dOne) 240)
  let s7 := dSub dOne (dDivNat (dMul x2 s8) 182)
  let s6 := dSub dOne (dDivNat (dMul x2 s7) 132)
  let s5 := dSub dOne (dDivNat (dMul x2 s6) 90)
  let s4 := dSub dOne (dDivNat (dMul x2 s5) 56)
  let s3 := dSub dOne (dDivNat (dMul x2 s4) 30)
  let s2 := dSub dOne (dDivNat (dMul x2 s3) 12)
  let s1 := dSub dOne (dDivNat (dMul x2 s2) 2)
  dWiden s1 3

lemma dCosPt_mem {x : ℤ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2 * DSCALE) :
    (dCosPt x).Mem (Real.cos ((x : ℝ) / (DSCALE : ℝ))) := by
  set t : ℝ := (x : ℝ) / (DSCALE : ℝ)
  have ht0 : 0 ≤ t := div_nonneg (by exact_mod_cast hx0) dscale_pos.le
  have ht2 : t ≤ 2 := by
    rw [div_le_iff₀ dscale_pos]
    exact_mod_cast hx2
  have hx2_mem : (dMul ⟨x, x⟩ ⟨x, x⟩).Mem (t * t) :=
    dMul_mem ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
  have hhorner : cosPoly 8 t =
      1 - t * t * (1 - t * t * (1 - t * t * (1 - t * t *
        (1 - t * t * (1 - t * t * (1 - t * t * (1 - t * t * 1 / 240) / 182) / 132) / 90) /
          56) / 30) / 12) / 2 := by
    unfold cosPoly
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
    ring
  have hpoly_mem : (dSub dOne (dDivNat (dMul (dMul ⟨x, x⟩ ⟨x, x⟩)
      (dSub dOne (dDivNat (dMul (dMul ⟨x, x⟩ ⟨x, x⟩)
      (dSub dOne (dDivNat (dMul (dMul ⟨x, x⟩ ⟨x, x⟩)
      (dSub dOne (dDivNat (dMul (dMul ⟨x, x⟩ ⟨x, x⟩)
      (dSub dOne (dDivNat (dMul (dMul ⟨x, x⟩ ⟨x, x⟩)
      (dSub dOne (dDivNat (dMul (dMul ⟨x, x⟩ ⟨x, x⟩)
      (dSub dOne (dDivNat (dMul (dMul ⟨x, x⟩ ⟨x, x⟩)
      (dSub dOne (dDivNat (dMul (dMul ⟨x, x⟩ ⟨x, x⟩) dOne) 240)))
        182))) 132))) 90))) 56))) 30))) 12))) 2)).Mem
      (cosPoly 8 t) := by
    rw [hhorner]
    refine dSub_mem dOne_mem (dDivNat_mem (n := 2) (dMul_mem hx2_mem ?_) (by norm_num))
    refine dSub_mem dOne_mem (dDivNat_mem (n := 12) (dMul_mem hx2_mem ?_) (by norm_num))
    refine dSub_mem dOne_mem (dDivNat_mem (n := 30) (dMul_mem hx2_mem ?_) (by norm_num))
    refine dSub_mem dOne_mem (dDivNat_mem (n := 56) (dMul_mem hx2_mem ?_) (by norm_num))
    refine dSub_mem dOne_mem (dDivNat_mem (n := 90) (dMul_mem hx2_mem ?_) (by norm_num))
    refine dSub_mem dOne_mem (dDivNat_mem (n := 132) (dMul_mem hx2_mem ?_) (by norm_num))
    refine dSub_mem dOne_mem (dDivNat_mem (n := 182) (dMul_mem hx2_mem ?_) (by norm_num))
    exact dSub_mem dOne_mem (dDivNat_mem (n := 240) (dMul_mem hx2_mem dOne_mem) (by norm_num))
  have hub : Real.cos t ≤ cosPoly 8 t := (cos_sin_alternating_bounds 4).1 t ht0
  have hlb : cosPoly 9 t ≤ Real.cos t := (cos_sin_alternating_bounds 4).2.2.1 t ht0
  have hdiff_eq : cosPoly 8 t - cosPoly 9 t = t ^ 18 / (Nat.factorial 18 : ℝ) := by
    unfold cosPoly
    conv_lhs => rhs; rw [Finset.sum_range_succ]
    norm_num
    ring
  have hdiff_le : |Real.cos t - cosPoly 8 t| ≤ (3 : ℝ) / (DSCALE : ℝ) := by
    rw [abs_le]
    have hpow : t ^ 18 ≤ (2 : ℝ) ^ 18 := pow_le_pow_left₀ ht0 ht2 18
    have h18 : t ^ 18 / (Nat.factorial 18 : ℝ) ≤ (3 : ℝ) / (DSCALE : ℝ) := by
      calc
        t ^ 18 / (Nat.factorial 18 : ℝ) ≤ (2 : ℝ) ^ 18 / (Nat.factorial 18 : ℝ) :=
          div_le_div_of_nonneg_right hpow (by positivity)
        _ ≤ (3 : ℝ) / (DSCALE : ℝ) := by norm_num [DSCALE, Nat.factorial]
    constructor <;> linarith
  exact dWiden_mem hpoly_mem (by simpa using hdiff_le)

/-- Certified `cos` on a subinterval of `[0, pi/2]` (using antitone `cos` on `[0, pi]`). -/
def dCosQuarter (I : Dyad) : Dyad :=
  ⟨(dCosPt I.hi).lo, (dCosPt I.lo).hi⟩

lemma dCosQuarter_mem {I : Dyad} {x : ℝ} (hI : I.Mem x)
    (h0 : 0 ≤ I.lo) (h2 : I.hi ≤ 2 * DSCALE) :
    (dCosQuarter I).Mem (Real.cos x) := by
  have hle_lh : I.lo ≤ I.hi := Int.cast_le.mp <|
    (div_le_div_iff_of_pos_right dscale_pos).mp (hI.1.trans hI.2)
  have hlo0 : 0 ≤ (I.lo : ℝ) / (DSCALE : ℝ) := div_nonneg (by exact_mod_cast h0) dscale_pos.le
  have hhi_pi : (I.hi : ℝ) / (DSCALE : ℝ) ≤ Real.pi := by
    have h2R : (I.hi : ℝ) / (DSCALE : ℝ) ≤ 2 := (div_le_iff₀ dscale_pos).mpr (by exact_mod_cast h2)
    linarith [Real.pi_gt_three]
  have hx_mem : x ∈ Set.Icc (0 : ℝ) Real.pi := ⟨hlo0.trans hI.1, hI.2.trans hhi_pi⟩
  have hlo_mem : (I.lo : ℝ) / (DSCALE : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨hlo0, (hI.1.trans hI.2).trans hhi_pi⟩
  have hhi_mem : (I.hi : ℝ) / (DSCALE : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨hlo0.trans (hI.1.trans hI.2), hhi_pi⟩
  have h1 := dCosPt_mem (h0.trans hle_lh) h2
  have h2' := dCosPt_mem h0 (hle_lh.trans h2)
  exact ⟨h1.1.trans (Real.strictAntiOn_cos.antitoneOn hx_mem hhi_mem hI.2),
         (Real.strictAntiOn_cos.antitoneOn hlo_mem hx_mem hI.1).trans h2'.2⟩

/-! ### Part 6: Certified `dLog` and `dLog2` via MVT on `log((1+t)/(1-t))` -/

/-- Odd polynomial `L_n(d) = 2 * sum_{k=0}^{n-1} d^(2k+1) / (2k+1)`. -/
noncomputable def atanhPoly (n : ℕ) (d : ℝ) : ℝ :=
  2 * ∑ k ∈ Finset.range n, d ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)

/-- Exact MVT remainder bound for `log((1+d)/(1-d))` on `|d| <= 1/4`:
`|log((1+d)/(1-d)) - atanhPoly n d| <= (32 / 15) * |d|^(2*n + 1)`. -/
theorem abs_log_div_sub_atanhPoly_le (n : ℕ) {d : ℝ} (hd : |d| ≤ 1 / 4) :
    |Real.log ((1 + d) / (1 - d)) - atanhPoly n d| ≤ (32 / 15 : ℝ) * |d| ^ (2 * n + 1) := by
  let f : ℝ → ℝ := fun t => Real.log ((1 + t) / (1 - t)) - atanhPoly n t
  let f' : ℝ → ℝ := fun t => 2 * t ^ (2 * n) / (1 - t ^ 2)
  have hderiv : ∀ t ∈ Set.Icc (-|d|) |d|, HasDerivAt f (f' t) t := by
    intro t ht
    have ht_abs : |t| ≤ 1 / 4 := (abs_le.mpr ht).trans hd
    have h1p : 0 < 1 + t := by linarith [(abs_le.mp ht_abs).1]
    have h1m : 0 < 1 - t := by linarith [(abs_le.mp ht_abs).2]
    have hlog_d : HasDerivAt (fun s => Real.log ((1 + s) / (1 - s))) (2 / (1 - t ^ 2)) t := by
      have hdiv : HasDerivAt (fun s : ℝ => (1 + s) / (1 - s))
          (((0 + 1) * (1 - t) - (1 + t) * (0 - 1)) / (1 - t) ^ 2) t :=
        ((hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id t)).fun_div
          ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)) h1m.ne'
      have hcomp := hdiv.log (div_pos h1p h1m).ne'
      convert hcomp using 1
      have h1mt2 : 1 - t ^ 2 ≠ 0 := by nlinarith
      field_simp [h1p.ne', h1m.ne', h1mt2]
      ring
    have hpoly_d : HasDerivAt (atanhPoly n) (2 * ∑ k ∈ Finset.range n, t ^ (2 * k)) t := by
      unfold atanhPoly
      refine (HasDerivAt.fun_sum fun k _ => ?_).const_mul 2
      have hpow := (hasDerivAt_pow (2 * k + 1) t).div_const ((2 * k + 1 : ℕ) : ℝ)
      convert hpow using 1
      have hne : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [Nat.add_sub_cancel]
      field_simp [hne]
    convert hlog_d.sub hpoly_d using 1
    -- Geometric sum identity: `1 / (1 - t^2) - sum_{k<n} (t^2)^k = (t^2)^n / (1 - t^2)`!
    have h1mt2 : 1 - t ^ 2 ≠ 0 := by nlinarith
    have hgeom : (∑ k ∈ Finset.range n, t ^ (2 * k)) * (1 - t ^ 2) = 1 - t ^ (2 * n) := by
      have hrew : ∀ k : ℕ, t ^ (2 * k) = (t ^ 2) ^ k := fun k => by rw [← pow_mul]
      simp_rw [hrew]
      exact geom_sum_mul_neg (t ^ 2) n
    dsimp only [f']
    field_simp [h1mt2]
    linarith [hgeom]
  have hf'_bound : ∀ t ∈ Set.Icc (-|d|) |d|, ‖f' t‖ ≤ (32 / 15 : ℝ) * |d| ^ (2 * n) := by
    intro t ht
    have ht_le_d : |t| ≤ |d| := abs_le.mpr ht
    have ht_le_4 : |t| ≤ 1 / 4 := ht_le_d.trans hd
    have hden : 15 / 16 ≤ 1 - t ^ 2 := by
      have hsq : t ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
        rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg t) ht_le_4 2
      linarith
    have hnum : t ^ (2 * n) ≤ |d| ^ (2 * n) := by
      have hsq : t ^ (2 * n) = |t| ^ (2 * n) := by
        rw [pow_mul, pow_mul, sq_abs]
      rw [hsq]
      exact pow_le_pow_left₀ (abs_nonneg t) ht_le_d (2 * n)
    have hnn : 0 ≤ f' t := by
      dsimp only [f']
      refine div_nonneg (mul_nonneg (by norm_num) ?_) (by linarith)
      rw [pow_mul]; exact pow_nonneg (sq_nonneg t) n
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    dsimp only [f']
    calc
      2 * t ^ (2 * n) / (1 - t ^ 2) ≤ 2 * |d| ^ (2 * n) / (15 / 16) :=
        div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left hnum (by norm_num)) (by norm_num) hden
      _ = (32 / 15 : ℝ) * |d| ^ (2 * n) := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := f') (s := Set.Icc (-|d|) |d|) (C := (32 / 15 : ℝ) * |d| ^ (2 * n))
    (fun t ht => (hderiv t ht).hasDerivWithinAt) hf'_bound (convex_Icc _ _)
    ⟨neg_nonpos.mpr (abs_nonneg d), abs_nonneg d⟩ ⟨neg_abs_le d, le_abs_self d⟩
  have hf0 : f 0 = 0 := by
    dsimp only [f, atanhPoly]
    simp
  rw [hf0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  calc
    |Real.log ((1 + d) / (1 - d)) - atanhPoly n d| = |f d| := rfl
    _ ≤ (32 / 15 : ℝ) * |d| ^ (2 * n) * |d| := hmvt
    _ = (32 / 15 : ℝ) * |d| ^ (2 * n + 1) := by rw [pow_succ]; ring

/-- Evaluate `atanhPoly 10` in `Dyad` arithmetic and widen by `+-1` ulp. -/
def dAtanh10 (d : Dyad) : Dyad :=
  let d2 := dMul d d
  let p0 := d
  let p1 := dMul p0 d2
  let p2 := dMul p1 d2
  let p3 := dMul p2 d2
  let p4 := dMul p3 d2
  let p5 := dMul p4 d2
  let p6 := dMul p5 d2
  let p7 := dMul p6 d2
  let p8 := dMul p7 d2
  let p9 := dMul p8 d2
  let s := dAdd (dAdd (dAdd (dAdd (dDivNat p0 1) (dDivNat p1 3))
                             (dAdd (dDivNat p2 5) (dDivNat p3 7)))
                      (dAdd (dAdd (dDivNat p4 9) (dDivNat p5 11))
                            (dAdd (dDivNat p6 13) (dDivNat p7 15))))
                (dAdd (dDivNat p8 17) (dDivNat p9 19))
  dWiden (dScaleInt 2 s) 1

lemma dAtanh10_mem {d : Dyad} {x : ℝ} (hd : d.Mem x) (hx : |x| ≤ 1 / 4) :
    (dAtanh10 d).Mem (Real.log ((1 + x) / (1 - x))) := by
  let d2 := dMul d d
  let p1 := dMul d d2
  let p2 := dMul p1 d2
  let p3 := dMul p2 d2
  let p4 := dMul p3 d2
  let p5 := dMul p4 d2
  let p6 := dMul p5 d2
  let p7 := dMul p6 d2
  let p8 := dMul p7 d2
  let p9 := dMul p8 d2
  have hx2 : d2.Mem (x * x) := dMul_mem hd hd
  have hp1 : p1.Mem (x ^ 3) := by
    simpa [p1, show x * (x * x) = x ^ 3 by ring] using dMul_mem hd hx2
  have hp2 : p2.Mem (x ^ 5) := by
    simpa [p2, show x ^ 3 * (x * x) = x ^ 5 by ring] using dMul_mem hp1 hx2
  have hp3 : p3.Mem (x ^ 7) := by
    simpa [p3, show x ^ 5 * (x * x) = x ^ 7 by ring] using dMul_mem hp2 hx2
  have hp4 : p4.Mem (x ^ 9) := by
    simpa [p4, show x ^ 7 * (x * x) = x ^ 9 by ring] using dMul_mem hp3 hx2
  have hp5 : p5.Mem (x ^ 11) := by
    simpa [p5, show x ^ 9 * (x * x) = x ^ 11 by ring] using dMul_mem hp4 hx2
  have hp6 : p6.Mem (x ^ 13) := by
    simpa [p6, show x ^ 11 * (x * x) = x ^ 13 by ring] using dMul_mem hp5 hx2
  have hp7 : p7.Mem (x ^ 15) := by
    simpa [p7, show x ^ 13 * (x * x) = x ^ 15 by ring] using dMul_mem hp6 hx2
  have hp8 : p8.Mem (x ^ 17) := by
    simpa [p8, show x ^ 15 * (x * x) = x ^ 17 by ring] using dMul_mem hp7 hx2
  have hp9 : p9.Mem (x ^ 19) := by
    simpa [p9, show x ^ 17 * (x * x) = x ^ 19 by ring] using dMul_mem hp8 hx2
  have hpoly_eq : atanhPoly 10 x =
      (2 : ℝ) * (((x / 1 + x ^ 3 / 3) + (x ^ 5 / 5 + x ^ 7 / 7)) +
                 ((x ^ 9 / 9 + x ^ 11 / 11) + (x ^ 13 / 13 + x ^ 15 / 15)) +
                 (x ^ 17 / 17 + x ^ 19 / 19)) := by
    unfold atanhPoly
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num
    ring
  have hs_mem : (dScaleInt 2
      (dAdd (dAdd (dAdd (dAdd (dDivNat d 1) (dDivNat p1 3))
                        (dAdd (dDivNat p2 5) (dDivNat p3 7)))
                  (dAdd (dAdd (dDivNat p4 9) (dDivNat p5 11))
                        (dAdd (dDivNat p6 13) (dDivNat p7 15))))
            (dAdd (dDivNat p8 17) (dDivNat p9 19)))).Mem
      (atanhPoly 10 x) := by
    rw [hpoly_eq]
    simpa using dScaleInt_mem 2
      (dAdd_mem (dAdd_mem (dAdd_mem (dAdd_mem (dDivNat_mem (n := 1) hd (by norm_num))
                                              (dDivNat_mem (n := 3) hp1 (by norm_num)))
                                    (dAdd_mem (dDivNat_mem (n := 5) hp2 (by norm_num))
                                              (dDivNat_mem (n := 7) hp3 (by norm_num))))
                          (dAdd_mem (dAdd_mem (dDivNat_mem (n := 9) hp4 (by norm_num))
                                              (dDivNat_mem (n := 11) hp5 (by norm_num)))
                                    (dAdd_mem (dDivNat_mem (n := 13) hp6 (by norm_num))
                                              (dDivNat_mem (n := 15) hp7 (by norm_num)))))
                (dAdd_mem (dDivNat_mem (n := 17) hp8 (by norm_num))
                          (dDivNat_mem (n := 19) hp9 (by norm_num))))
  have hrem := abs_log_div_sub_atanhPoly_le 10 hx
  have hrem_le : |Real.log ((1 + x) / (1 - x)) - atanhPoly 10 x| ≤ (1 : ℝ) / (DSCALE : ℝ) := by
    refine hrem.trans ?_
    have hpow : |x| ^ 21 ≤ (1 / 4 : ℝ) ^ 21 := pow_le_pow_left₀ (abs_nonneg x) hx 21
    calc
      (32 / 15 : ℝ) * |x| ^ 21 ≤ (32 / 15 : ℝ) * (1 / 4 : ℝ) ^ 21 :=
        mul_le_mul_of_nonneg_left hpow (by norm_num)
      _ ≤ (1 : ℝ) / (DSCALE : ℝ) := by norm_num [DSCALE]
  exact dWiden_mem hs_mem (by simpa using hrem_le)

/-- Certified `log(y / 2^36)` given explicit dyadic exponent `e : Int` such that
`y / 2^(36 + e) in [3/5, 5/3]` (so `|d| = |(m-1)/(m+1)| <= 1/4`). -/
def dLogWithExp (e : ℤ) (y : ℤ) : Dyad :=
  let m : Dyad :=
    if 0 ≤ e then dDivNat ⟨y, y⟩ (2 ^ e.toNat)
    else dScaleInt (2 ^ (-e).toNat) ⟨y, y⟩
  let d : Dyad := dDiv (dSub m dOne) (dAdd m dOne)
  dAdd (dScaleInt e dLn2) (dAtanh10 d)

lemma dLogWithExp_mem (e : ℤ) {y : ℤ} (hy : 0 < y)
    (hm_lo : 3 * ((2 : ℝ) ^ e) * (DSCALE : ℝ) ≤ 5 * (y : ℝ))
    (hm_hi : 3 * (y : ℝ) ≤ 5 * ((2 : ℝ) ^ e) * (DSCALE : ℝ)) :
    (dLogWithExp e y).Mem (Real.log ((y : ℝ) / (DSCALE : ℝ))) := by
  set yR : ℝ := (y : ℝ) / (DSCALE : ℝ)
  have hyR : 0 < yR := div_pos (Int.cast_pos.mpr hy) dscale_pos
  have h2e_pos : (0 : ℝ) < (2 : ℝ) ^ e := zpow_pos (by norm_num) e
  set mR : ℝ := yR / (2 : ℝ) ^ e
  have hm_bounds : (3 : ℝ) / 5 ≤ mR ∧ mR ≤ 5 / 3 := by
    dsimp only [mR, yR]
    constructor
    · rw [div_le_div_iff₀ (by norm_num) h2e_pos, div_mul_eq_mul_div, le_div_iff₀ dscale_pos]
      linarith
    · rw [div_le_div_iff₀ h2e_pos (by norm_num), div_mul_eq_mul_div, div_le_iff₀ dscale_pos]
      linarith
  have hm_pos : 0 < mR := lt_of_lt_of_le (by norm_num) hm_bounds.1
  let m : Dyad :=
    if 0 ≤ e then dDivNat ⟨y, y⟩ (2 ^ e.toNat)
    else dScaleInt (2 ^ (-e).toNat) ⟨y, y⟩
  have hm_mem : m.Mem mR := by
    dsimp only [m, mR, yR]
    split_ifs with he
    · have hp_pos : 0 < 2 ^ e.toNat := by positivity
      have hcast : ((2 ^ e.toNat : ℕ) : ℝ) = (2 : ℝ) ^ e := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, Int.toNat_of_nonneg he]
      rw [← hcast]
      exact dDivNat_mem ⟨le_rfl, le_rfl⟩ hp_pos
    · have hne : 0 ≤ -e := by omega
      have hcast : ((2 ^ (-e).toNat : ℤ) : ℝ) = ((2 : ℝ) ^ e)⁻¹ := by
        push_cast
        rw [← zpow_natCast, Int.toNat_of_nonneg hne, zpow_neg]
      rw [div_eq_mul_inv, mul_comm, ← hcast]
      exact dScaleInt_mem (2 ^ (-e).toNat) ⟨le_rfl, le_rfl⟩
  have hm_add_pos : 0 < (dAdd m dOne).lo := by
    have hmlo : 0 ≤ m.lo := by
      dsimp only [m]
      split_ifs with he
      · unfold dDivNat fdiv
        exact Int.ediv_nonneg hy.le (by positivity)
      · unfold dScaleInt
        have hpos2 : (0 : ℤ) ≤ 2 ^ (-e).toNat := by positivity
        simp only [hpos2, ↓reduceIte]
        exact mul_nonneg hpos2 hy.le
    change 0 < m.lo + DSCALE
    unfold DSCALE
    omega
  set dR : ℝ := (mR - 1) / (mR + 1)
  have hd_mem : (dDiv (dSub m dOne) (dAdd m dOne)).Mem dR :=
    dDiv_mem (dSub_mem hm_mem dOne_mem) (dAdd_mem hm_mem dOne_mem) hm_add_pos
  have hd_abs : |dR| ≤ 1 / 4 := by
    dsimp only [dR]
    rw [abs_le, le_div_iff₀ (by linarith), div_le_iff₀ (by linarith)]
    constructor <;> linarith [hm_bounds.1, hm_bounds.2]
  have hfrac : (1 + dR) / (1 - dR) = mR := by
    dsimp only [dR]
    have h1 : mR + 1 ≠ 0 := by linarith
    field_simp [h1]
    ring
  have hlog_eq : Real.log yR = (e : ℝ) * Real.log 2 + Real.log ((1 + dR) / (1 - dR)) := by
    rw [hfrac]
    have hm_eq : yR = (2 : ℝ) ^ e * mR := by
      dsimp only [mR]; field_simp [h2e_pos.ne']
    rw [hm_eq, Real.log_mul h2e_pos.ne' hm_pos.ne', Real.log_zpow]
  rw [hlog_eq]
  exact dAdd_mem (dScaleInt_mem e dLn2_mem) (dAtanh10_mem hd_mem hd_abs)

/-- Automatic dyadic exponent chooser for `y > 0` putting `y / 2^(36+e) in [3/4, 3/2]`. -/
def chooseLogExp (y : ℤ) : ℤ :=
  if y ≤ 0 then 0
  else
    let k := Nat.log2 y.toNat
    if 3 * 2 ^ k ≤ 2 * y.toNat then ((k + 1 : ℕ) : ℤ) - (DBITS : ℤ)
    else (k : ℤ) - (DBITS : ℤ)

/-- Certified `log(y / 2^36)` with automatic exponent `e = chooseLogExp y`. -/
def dLogPt (y : ℤ) : Dyad := dLogWithExp (chooseLogExp y) y

lemma dLogPt_mem {y : ℤ} (hy : 0 < y) :
    (dLogPt y).Mem (Real.log ((y : ℝ) / (DSCALE : ℝ))) := by
  have hy_nat : y.toNat ≠ 0 := by omega
  have hy_eq : (y.toNat : ℝ) = (y : ℝ) := by
    have : (y.toNat : ℤ) = y := Int.toNat_of_nonneg hy.le
    exact_mod_cast this
  set k := Nat.log2 y.toNat
  have hlo_nat : 2 ^ k ≤ y.toNat := Nat.log2_self_le hy_nat
  have hhi_nat : y.toNat < 2 ^ (k + 1) := (Nat.log2_lt hy_nat).mp (Nat.lt_succ_self k)
  have hnot : ¬ y ≤ 0 := not_le.mpr hy
  have hloR : (2 : ℝ) ^ k ≤ (y : ℝ) := by rw [← hy_eq]; exact_mod_cast hlo_nat
  have hhiR : (y : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by rw [← hy_eq]; exact_mod_cast hhi_nat.le
  unfold dLogPt chooseLogExp
  simp only [hnot, ↓reduceIte]
  split_ifs with hbump
  · have hbumpR : 3 * (2 : ℝ) ^ k ≤ 2 * (y : ℝ) := by rw [← hy_eq]; exact_mod_cast hbump
    have hpow : (2 : ℝ) ^ (((k + 1 : ℕ) : ℤ) - (DBITS : ℤ)) * (DSCALE : ℝ) = (2 : ℝ) ^ (k + 1) := by
      rw [dscale_eq_pow, ← zpow_natCast (2 : ℝ) DBITS, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      have : ((k + 1 : ℕ) : ℤ) - (DBITS : ℤ) + (DBITS : ℤ) = ((k + 1 : ℕ) : ℤ) := by ring
      rw [this, zpow_natCast]
    have h2k1 : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by rw [pow_succ']
    refine dLogWithExp_mem _ hy ?_ ?_
    · rw [mul_assoc, hpow, h2k1]; linarith
    · rw [mul_assoc, hpow]; linarith
  · have hnbump : 2 * y.toNat ≤ 3 * 2 ^ k := by
      have : ¬ 3 * 2 ^ k ≤ 2 * y.toNat := by simpa [k] using hbump
      omega
    have hnbumpR : 2 * (y : ℝ) ≤ 3 * (2 : ℝ) ^ k := by
      rw [← hy_eq]; exact_mod_cast hnbump
    have hpow : (2 : ℝ) ^ ((k : ℤ) - (DBITS : ℤ)) * (DSCALE : ℝ) = (2 : ℝ) ^ k := by
      rw [dscale_eq_pow, ← zpow_natCast (2 : ℝ) DBITS, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      have : (k : ℤ) - (DBITS : ℤ) + (DBITS : ℤ) = (k : ℤ) := by ring
      rw [this, zpow_natCast]
    refine dLogWithExp_mem _ hy ?_ ?_
    · rw [mul_assoc, hpow]; linarith
    · rw [mul_assoc, hpow]; linarith

/-- Certified `Real.log` on a positive interval `I` (`0 < I.lo`). -/
def dLog (I : Dyad) : Dyad := ⟨(dLogPt I.lo).lo, (dLogPt I.hi).hi⟩

lemma dLog_mem {I : Dyad} {x : ℝ} (hI : I.Mem x) (hpos : 0 < I.lo) :
    (dLog I).Mem (Real.log x) := by
  have hle : I.lo ≤ I.hi := Int.cast_le.mp <|
    (div_le_div_iff_of_pos_right dscale_pos).mp (hI.1.trans hI.2)
  have hhi_pos : 0 < I.hi := lt_of_lt_of_le hpos hle
  have hloR : 0 < (I.lo : ℝ) / (DSCALE : ℝ) := div_pos (Int.cast_pos.mpr hpos) dscale_pos
  have hx_pos : 0 < x := lt_of_lt_of_le hloR hI.1
  have h1 := dLogPt_mem hpos
  have h2 := dLogPt_mem hhi_pos
  exact ⟨h1.1.trans (Real.log_le_log hloR hI.1), (Real.log_le_log hx_pos hI.2).trans h2.2⟩

/-- Certified base-2 logarithm `log_2(x) = log(x) / log(2)`. -/
def dLog2 (I : Dyad) : Dyad := dDiv (dLog I) dLn2

lemma dLog2_mem {I : Dyad} {x : ℝ} (hI : I.Mem x) (hpos : 0 < I.lo) :
    (dLog2 I).Mem (Real.logb 2 x) := by
  rw [Real.logb]
  exact dDiv_mem (dLog_mem hI hpos) dLn2_mem (by decide)

/-- Sum of `Fin m -> Dyad` without intermediate rounding. -/
def dSum {m : ℕ} (f : Fin m → Dyad) : Dyad :=
  ⟨∑ i : Fin m, (f i).lo, ∑ i : Fin m, (f i).hi⟩

lemma dSum_mem {m : ℕ} {f : Fin m → Dyad} {g : Fin m → ℝ}
    (hf : ∀ i : Fin m, (f i).Mem (g i)) :
    (dSum f).Mem (∑ i : Fin m, g i) := by
  unfold Dyad.Mem dSum
  push_cast
  rw [div_eq_mul_inv, div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul]
  constructor
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [← div_eq_mul_inv]; exact (hf i).1
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [← div_eq_mul_inv]; exact (hf i).2

/-- Certified upper bound on `Real.sqrt (x / 2^36)`: if `0 <= s` and `x * 2^36 <= s * s`,
then `Real.sqrt (x / 2^36) <= s / 2^36`. -/
lemma dSqrtUb_sound {x s : ℤ} (hs : 0 ≤ s) (hsq : x * DSCALE ≤ s * s) :
    Real.sqrt ((x : ℝ) / (DSCALE : ℝ)) ≤ (s : ℝ) / (DSCALE : ℝ) := by
  rw [Real.sqrt_le_left (div_nonneg (by exact_mod_cast hs) dscale_pos.le)]
  rw [div_pow, div_le_div_iff₀ dscale_pos (sq_pos_of_pos dscale_pos)]
  have hR : ((x * DSCALE : ℤ) : ℝ) ≤ ((s * s : ℤ) : ℝ) := Int.cast_le.mpr hsq
  push_cast at hR
  nlinarith [dscale_pos]

end Papers.subset_sum_product_0488
