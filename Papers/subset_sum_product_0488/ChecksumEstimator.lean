module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.ZMod.Basic

/-!
# Section 4: Unified Finite-Group Fourier Checksum Estimator

Parameterized over an arbitrary finite additive abelian group `G` equipped with an
orthonormal Fourier character pairing `FourierGroup G` and a finite phase circle `ZMod Q`,
instantiated immediately for:
1. Additive Subset Sum modulo a random prime `P` (`G = ZMod P`, `Q = P`);
2. Multiplicative Exact Subset Product via BSGS discrete logs (`G = ZMod (P - 1) x ZMod N1`,
   `Q = (P - 1) * N1`), with zero primality assumption on `G` or `Q`.

Proves:
- Exact finite Fourier inversion `V_rho = |G|^{-1} sum_{k : G} J_rho(k)` (eq. 4.3);
- Exact magnitude factorization `‖J_rho(k)‖^2 = prod_i (2 + 2 cos(2 pi x_i(k) / Q))` (eq. 4.4);
- Independent bounded-coordinate variance & Chebyshev concentration on `(Fin n -> ZMod Q)`;
- Finite Radon-Nikodym change-of-measure coverage bound (Lemma 4.2(i));
- Exact finite-sum expectations `E[2^S] = 1` and `E_{phi, theta}[2^{S_h + S_l}] = 1` (eq. 4.14,
  Lemma 4.2(ii)-(iii));
- Exact match multiplicity identity `L_pi = sum_nu |A_nu| |B_nu| = sum_k mu_pi(k)` (eqs. 4.15-4.16);
- Inverse-multiplicity importance sampling unbiasedness, conditional MSE (eq. 4.20),
  pointwise domination (eq. 4.24), unconditional phase expectation & Theorem 4.1;
- BSGS discrete-log preprocessing bound `O(n * sqrt(P)) <= O(2^(0.2588 n)) << 2^(0.48885 n)`.
-/

public section

namespace Papers.subset_sum_product_0488

open scoped BigOperators

/-! ### Part 1: Additive Characters on `ZMod M` and Product Groups `G1 x G2` -/

/-- Primitive additive character `e_M(x) = exp(2 * pi * i * x.val / M)` on `ZMod M`. -/
noncomputable def zmodChar (M : ℕ) (x : ZMod M) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) / (M : ℂ))

lemma zmodChar_zero (M : ℕ) : zmodChar M 0 = 1 := by
  simp [zmodChar]

lemma zmodChar_norm (M : ℕ) (x : ZMod M) : ‖zmodChar M x‖ = 1 := by
  unfold zmodChar
  have harg : 2 * Real.pi * Complex.I * (x.val : ℂ) / (M : ℂ) =
      ((2 * Real.pi * (x.val : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

lemma zmodChar_add {M : ℕ} [NeZero M] (x y : ZMod M) :
    zmodChar M (x + y) = zmodChar M x * zmodChar M y := by
  unfold zmodChar
  rw [← Complex.exp_add]
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hval : ((x + y).val : ℕ) = (x.val + y.val) % M := ZMod.val_add x y
  have hdiv : (x.val + y.val : ℕ) = M * ((x.val + y.val) / M) + (x.val + y.val) % M :=
    (Nat.div_add_mod (x.val + y.val) M).symm
  set q : ℕ := (x.val + y.val) / M
  have hcast : ((x + y).val : ℂ) = (x.val : ℂ) + (y.val : ℂ) - (M : ℂ) * (q : ℂ) := by
    have hN : ((x.val + y.val : ℕ) : ℂ) = (M : ℂ) * (q : ℂ) + (((x.val + y.val) % M : ℕ) : ℂ) := by
      exact_mod_cast hdiv
    rw [hval]
    push_cast at hN ⊢
    linear_combination -hN
  have harg :
      2 * Real.pi * Complex.I * ((x + y).val : ℂ) / (M : ℂ) =
      (2 * Real.pi * Complex.I * (x.val : ℂ) / (M : ℂ) +
       2 * Real.pi * Complex.I * (y.val : ℂ) / (M : ℂ)) +
      (-(q : ℤ) : ℤ) * (2 * Real.pi * Complex.I) := by
    rw [hcast]
    push_cast
    field_simp [hM]
    ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma zmodChar_neg {M : ℕ} [NeZero M] (x : ZMod M) :
    zmodChar M (-x) = star (zmodChar M x) := by
  have hmul : zmodChar M (-x) * zmodChar M x = 1 := by
    rw [← zmodChar_add, neg_add_cancel, zmodChar_zero]
  have hstar : star (zmodChar M x) * zmodChar M x = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, zmodChar_norm]
    norm_num
  have hne : zmodChar M x ≠ 0 := by
    intro h0; have := zmodChar_norm M x; rw [h0, norm_zero] at this; norm_num at this
  exact mul_right_cancel₀ hne (hmul.trans hstar.symm)

lemma zmodChar_eq_one_iff {M : ℕ} [NeZero M] (x : ZMod M) :
    zmodChar M x = 1 ↔ x = 0 := by
  constructor
  · intro h
    unfold zmodChar at h
    rw [Complex.exp_eq_one_iff] at h
    obtain ⟨n, hn⟩ := h
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
    have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      apply mul_ne_zero
      · exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      · exact Complex.I_ne_zero
    have hrat : (((x.val : ℝ) / (M : ℝ) : ℝ) : ℂ) = ((n : ℝ) : ℂ) := by
      have h1 : 2 * Real.pi * Complex.I * (((x.val : ℝ) / (M : ℝ) : ℝ) : ℂ) =
          ((n : ℝ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        simpa [mul_div_assoc] using hn
      exact mul_left_cancel₀ h2piI (by linear_combination h1)
    have hre : (x.val : ℝ) / (M : ℝ) = (n : ℝ) := Complex.ofReal_injective hrat
    have hlt : (x.val : ℝ) / (M : ℝ) < 1 := by
      rw [div_lt_one hMpos]
      exact_mod_cast x.val_lt
    have hnn : (0 : ℝ) ≤ (x.val : ℝ) / (M : ℝ) := div_nonneg (Nat.cast_nonneg _) hMpos.le
    have hn0 : n = 0 := by
      have h1 : (0 : ℝ) ≤ (n : ℝ) := by linarith
      have h2 : (n : ℝ) < 1 := by linarith
      have h1z : (0 : ℤ) ≤ n := by exact_mod_cast h1
      have h2z : n < 1 := by exact_mod_cast h2
      omega
    rw [hn0, Int.cast_zero] at hre
    have hx0 : (x.val : ℝ) = 0 := (div_eq_zero_iff.mp hre).resolve_right hMpos.ne'
    have hxval : x.val = 0 := Nat.cast_eq_zero.mp hx0
    exact (ZMod.val_eq_zero x).mp hxval
  · rintro rfl; exact zmodChar_zero M

/-- Exact magnitude-squared identity `‖1 + e_M(x)‖^2 = 2 + 2 cos(2 * pi * x.val / M)`. -/
lemma norm_sq_one_add_zmodChar (M : ℕ) (x : ZMod M) :
    ‖(1 : ℂ) + zmodChar M x‖ ^ 2 = 2 + 2 * Real.cos (2 * Real.pi * (x.val : ℝ) / (M : ℝ)) := by
  set θ : ℝ := 2 * Real.pi * (x.val : ℝ) / (M : ℝ)
  have hz : zmodChar M x = Complex.exp ((θ : ℂ) * Complex.I) := by
    unfold zmodChar
    congr 1
    dsimp only [θ]
    push_cast
    ring
  rw [hz, Complex.exp_mul_I, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.one_re, Complex.cos_ofReal_re,
    Complex.mul_re, Complex.sin_ofReal_re, Complex.I_re, Complex.sin_ofReal_im, Complex.I_im,
    Complex.add_im, Complex.one_im, Complex.cos_ofReal_im, Complex.mul_im]
  have hsc := Real.sin_sq_add_cos_sq θ
  nlinarith

/-- Character orthogonality on `ZMod M`: `sum_{k : ZMod M} e_M(k * x) = M * 1_{x = 0}`. -/
lemma sum_zmodChar_mul {M : ℕ} [NeZero M] (x : ZMod M) :
    ∑ k : ZMod M, zmodChar M (k * x) = if x = 0 then (M : ℂ) else 0 := by
  by_cases hx : x = 0
  · subst hx
    simp [zmodChar_zero, ZMod.card]
  · simp only [hx, ↓reduceIte]
    have hne : zmodChar M x ≠ 1 := mt (zmodChar_eq_one_iff x).mp hx
    have hshift :
        zmodChar M x * (∑ k : ZMod M, zmodChar M (k * x)) =
        ∑ k : ZMod M, zmodChar M (k * x) := by
      rw [Finset.mul_sum]
      have hterm : ∀ k : ZMod M, zmodChar M x * zmodChar M (k * x) =
          zmodChar M ((k + 1) * x) := fun k => by
        rw [← zmodChar_add]
        congr 1; ring
      simp_rw [hterm]
      exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod M)) _ _ (fun _ => rfl)
    have hfac : (zmodChar M x - 1) * (∑ k : ZMod M, zmodChar M (k * x)) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)

/-- Abstract finite additive abelian Fourier group equipped with a phase-circle lift into `ZMod Q`.
Every theorem in Section 4 is proved once over `FourierGroup G Q` and instantiated both for
`ZMod P` (additive Subset Sum) and `ZMod (P - 1) x ZMod N1` (multiplicative Subset Product). -/
structure FourierGroup (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (Q : ℕ) where
  /-- Phase-circle pairing `angle k x in ZMod Q` representing the character `e_Q(angle k x)`. -/
  angle : G → G → ZMod Q
  /-- Additivity of `angle k ·` in the second argument. -/
  angle_add_right : ∀ k x y, angle k (x + y) = angle k x + angle k y
  /-- Zero mapping in the second argument. -/
  angle_zero_right : ∀ k, angle k 0 = 0
  /-- Negation in the second argument. -/
  angle_neg_right : ∀ k x, angle k (-x) = -angle k x
  /-- Character orthogonality over `G`. -/
  sum_char_eq : ∀ x : G, ∑ k : G, zmodChar Q (angle k x) =
      if x = 0 then (Fintype.card G : ℂ) else 0

/-- Instantiation 1 (Additive Subset Sum): `G = ZMod M`, `Q = M`. -/
def fourierZMod (M : ℕ) [NeZero M] : FourierGroup (ZMod M) M where
  angle k x := k * x
  angle_add_right k x y := mul_add k x y
  angle_zero_right k := mul_zero k
  angle_neg_right k x := mul_neg k x
  sum_char_eq x := by simpa [ZMod.card] using sum_zmodChar_mul x

lemma fourierZMod_angle_add_left (M : ℕ) [NeZero M] (k₁ k₂ x : ZMod M) :
    (fourierZMod M).angle (k₁ + k₂) x =
      (fourierZMod M).angle k₁ x + (fourierZMod M).angle k₂ x :=
  add_mul k₁ k₂ x

/-- Scaling homomorphism `ZMod M1 -> ZMod (M1 * M2)` via `x.val * M2`,
matching `e_{M1}(x) = e_{M1*M2}(x.val * M2)`. -/
lemma zmodChar_mul_right {M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂] (x : ZMod M₁) :
    zmodChar (M₁ * M₂) (((x.val * M₂ : ℕ) : ZMod (M₁ * M₂))) = zmodChar M₁ x := by
  have hlt : x.val * M₂ < M₁ * M₂ := Nat.mul_lt_mul_of_pos_right x.val_lt (NeZero.pos M₂)
  unfold zmodChar
  rw [ZMod.val_natCast_of_lt hlt]
  congr 1
  have hM₂ : (M₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M₂)
  push_cast
  field_simp [hM₂]

lemma zmodChar_mul_left {M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂] (y : ZMod M₂) :
    zmodChar (M₁ * M₂) (((M₁ * y.val : ℕ) : ZMod (M₁ * M₂))) = zmodChar M₂ y := by
  have hlt : M₁ * y.val < M₁ * M₂ := Nat.mul_lt_mul_of_pos_left y.val_lt (NeZero.pos M₁)
  unfold zmodChar
  rw [ZMod.val_natCast_of_lt hlt]
  congr 1
  have hM₁ : (M₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M₁)
  push_cast
  field_simp [hM₁]

/-- Exact additive embedding `ZMod M₁ ->+ ZMod (M₁ * M₂)` sending
`x` to `(x.val * M₂ : ZMod (M₁ * M₂))`. -/
lemma zmod_scale_right_add {M₁ M₂ : ℕ} [NeZero M₁] (x y : ZMod M₁) :
    ((((x + y).val * M₂ : ℕ) : ZMod (M₁ * M₂))) =
    (((x.val * M₂ : ℕ) : ZMod (M₁ * M₂))) + (((y.val * M₂ : ℕ) : ZMod (M₁ * M₂))) := by
  rw [ZMod.val_add]
  have hdiv : x.val + y.val = M₁ * ((x.val + y.val) / M₁) + (x.val + y.val) % M₁ :=
    (Nat.div_add_mod (x.val + y.val) M₁).symm
  have hmul : (x.val + y.val) * M₂ =
      (M₁ * M₂) * ((x.val + y.val) / M₁) + ((x.val + y.val) % M₁) * M₂ := by
    calc
      (x.val + y.val) * M₂ = (M₁ * ((x.val + y.val) / M₁) + (x.val + y.val) % M₁) * M₂ := by
        conv_lhs => rw [hdiv]
      _ = (M₁ * M₂) * ((x.val + y.val) / M₁) + ((x.val + y.val) % M₁) * M₂ := by ring
  have hcast : (((x.val + y.val) * M₂ : ℕ) : ZMod (M₁ * M₂)) =
      ((((x.val + y.val) % M₁) * M₂ : ℕ) : ZMod (M₁ * M₂)) := by
    rw [hmul, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
  rw [← hcast, add_mul, Nat.cast_add]

lemma zmod_scale_left_add {M₁ M₂ : ℕ} [NeZero M₂] (x y : ZMod M₂) :
    (((M₁ * (x + y).val : ℕ) : ZMod (M₁ * M₂))) =
    (((M₁ * x.val : ℕ) : ZMod (M₁ * M₂))) + (((M₁ * y.val : ℕ) : ZMod (M₁ * M₂))) := by
  rw [ZMod.val_add]
  have hdiv : x.val + y.val = M₂ * ((x.val + y.val) / M₂) + (x.val + y.val) % M₂ :=
    (Nat.div_add_mod (x.val + y.val) M₂).symm
  have hmul : M₁ * (x.val + y.val) =
      (M₁ * M₂) * ((x.val + y.val) / M₂) + M₁ * ((x.val + y.val) % M₂) := by
    calc
      M₁ * (x.val + y.val) = M₁ * (M₂ * ((x.val + y.val) / M₂) + (x.val + y.val) % M₂) := by
        conv_lhs => rw [hdiv]
      _ = (M₁ * M₂) * ((x.val + y.val) / M₂) + M₁ * ((x.val + y.val) % M₂) := by ring
  have hcast : ((M₁ * (x.val + y.val) : ℕ) : ZMod (M₁ * M₂)) =
      ((M₁ * ((x.val + y.val) % M₂) : ℕ) : ZMod (M₁ * M₂)) := by
    rw [hmul, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
  rw [← hcast, mul_add, Nat.cast_add]

/-- Instantiation 2 (Multiplicative Exact Subset Product):
`G = ZMod M₁ x ZMod M₂`, `Q = M₁ * M₂` (used with `M₁ = P - 1`, `M₂ = n * N₀ + 1`). -/
def fourierZModProd (M₁ M₂ : ℕ) [NeZero M₁] [NeZero M₂] :
    FourierGroup (ZMod M₁ × ZMod M₂) (M₁ * M₂) where
  angle k x :=
    ((((k.1 * x.1).val * M₂ : ℕ) : ZMod (M₁ * M₂))) +
    (((M₁ * (k.2 * x.2).val : ℕ) : ZMod (M₁ * M₂)))
  angle_add_right k x y := by
    simp only [Prod.fst_add, Prod.snd_add, mul_add]
    rw [zmod_scale_right_add, zmod_scale_left_add]
    abel
  angle_zero_right k := by simp
  angle_neg_right k x := by
    have hadd :
        (((((k.1 * (-x.1)).val * M₂ : ℕ) : ZMod (M₁ * M₂))) +
         (((M₁ * (k.2 * (-x.2)).val : ℕ) : ZMod (M₁ * M₂)))) +
        (((((k.1 * x.1).val * M₂ : ℕ) : ZMod (M₁ * M₂))) +
         (((M₁ * (k.2 * x.2).val : ℕ) : ZMod (M₁ * M₂)))) = 0 := by
      have h1 : ((((k.1 * (-x.1)).val * M₂ : ℕ) : ZMod (M₁ * M₂))) +
          ((((k.1 * x.1).val * M₂ : ℕ) : ZMod (M₁ * M₂))) = 0 := by
        rw [← zmod_scale_right_add, mul_neg, neg_add_cancel]; simp
      have h2 : (((M₁ * (k.2 * (-x.2)).val : ℕ) : ZMod (M₁ * M₂))) +
          (((M₁ * (k.2 * x.2).val : ℕ) : ZMod (M₁ * M₂))) = 0 := by
        rw [← zmod_scale_left_add, mul_neg, neg_add_cancel]; simp
      calc
        _ = (((((k.1 * (-x.1)).val * M₂ : ℕ) : ZMod (M₁ * M₂))) +
              ((((k.1 * x.1).val * M₂ : ℕ) : ZMod (M₁ * M₂)))) +
            ((((M₁ * (k.2 * (-x.2)).val : ℕ) : ZMod (M₁ * M₂))) +
              (((M₁ * (k.2 * x.2).val : ℕ) : ZMod (M₁ * M₂)))) := by abel
        _ = 0 + 0 := by rw [h1, h2]
        _ = 0 := zero_add 0
    exact eq_neg_of_add_eq_zero_left hadd
  sum_char_eq x := by
    have hprod : ∀ k : ZMod M₁ × ZMod M₂,
        zmodChar (M₁ * M₂)
          (((((k.1 * x.1).val * M₂ : ℕ) : ZMod (M₁ * M₂))) +
           (((M₁ * (k.2 * x.2).val : ℕ) : ZMod (M₁ * M₂)))) =
        zmodChar M₁ (k.1 * x.1) * zmodChar M₂ (k.2 * x.2) := fun k => by
      rw [zmodChar_add, zmodChar_mul_right, zmodChar_mul_left]
    simp_rw [hprod]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sum_zmodChar_mul]
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul]
    by_cases h1 : x.1 = 0 <;> by_cases h2 : x.2 = 0
    · have hx : x = 0 := Prod.ext h1 h2
      simp [hx]
    · have hx : x ≠ 0 := fun h => h2 (congrArg Prod.snd h)
      simp [h2, hx]
    · have hx : x ≠ 0 := fun h => h1 (congrArg Prod.fst h)
      simp [h1, hx]
    · have hx : x ≠ 0 := fun h => h1 (congrArg Prod.fst h)
      simp [h1, hx]

lemma fourierZModProd_angle_add_left (M₁ M₂ : ℕ) [NeZero M₁] [NeZero M₂]
    (k₁ k₂ x : ZMod M₁ × ZMod M₂) :
    (fourierZModProd M₁ M₂).angle (k₁ + k₂) x =
      (fourierZModProd M₁ M₂).angle k₁ x + (fourierZModProd M₁ M₂).angle k₂ x := by
  dsimp only [fourierZModProd]
  simp only [Prod.fst_add, Prod.snd_add, add_mul]
  rw [zmod_scale_right_add, zmod_scale_left_add]
  abel

/-! ### Part 2: Exact Fourier Inversion & Magnitude Identity (eqs. 4.1-4.4) -/

section FourierInversion

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
variable {Q n : ℕ} [NeZero Q]

/-- Subset phase checksum `chi_phi(I) = prod_{i in I} e_Q(phi_i)`. -/
noncomputable def subsetPhaseChar (φ : Fin n → ZMod Q) (I : Finset (Fin n)) : ℂ :=
  ∏ i ∈ I, zmodChar Q (φ i)

omit [NeZero Q] in
lemma norm_subsetPhaseChar (φ : Fin n → ZMod Q) (I : Finset (Fin n)) :
    ‖subsetPhaseChar φ I‖ = 1 := by
  unfold subsetPhaseChar
  rw [norm_prod]
  simp [zmodChar_norm]

/-- Exact modular bin checksum `V_rho = sum_{I : sum_{i in I} b_i = rho} chi_phi(I)` (eq. 4.1). -/
noncomputable def binChecksum (b : Fin n → G) (φ : Fin n → ZMod Q) (ρ : G) : ℂ :=
  ∑ I : Finset (Fin n), if (∑ i ∈ I, b i) = ρ then subsetPhaseChar φ I else 0

omit [NeZero Q] [Fintype G] in
lemma binChecksum_eq_sum_filter (b : Fin n → G) (φ : Fin n → ZMod Q) (ρ : G) :
    binChecksum b φ ρ =
      ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin n) => (∑ i ∈ I, b i) = ρ),
        subsetPhaseChar φ I := by
  unfold binChecksum
  rw [Finset.sum_filter]

/-- Frequency-`k` shifted coordinate angle `x_i(k) = phi_i + angle k (b_i) in ZMod Q`. -/
def shiftedAngle (FG : FourierGroup G Q) (b : Fin n → G) (φ : Fin n → ZMod Q)
    (k : G) (i : Fin n) : ZMod Q :=
  φ i + FG.angle k (b i)

omit [NeZero Q] in
lemma shiftedAngle_def (FG : FourierGroup G Q) (b : Fin n → G) (φ : Fin n → ZMod Q)
    (k : G) (i : Fin n) :
    shiftedAngle FG b φ k i = φ i + FG.angle k (b i) := by rfl

/-- Fourier product `J_rho(k) = e_Q(-angle k rho) * prod_i (1 + e_Q(x_i(k)))` (eq. 4.2). -/
noncomputable def fourierIntegrand (FG : FourierGroup G Q) (b : Fin n → G)
    (φ : Fin n → ZMod Q) (ρ : G) (k : G) : ℂ :=
  zmodChar Q (FG.angle k (-ρ)) * ∏ i : Fin n, ((1 : ℂ) + zmodChar Q (shiftedAngle FG b φ k i))

omit [NeZero Q] in
lemma fourierGroup_angle_sum (FG : FourierGroup G Q) (k : G) (I : Finset (Fin n)) (b : Fin n → G) :
    FG.angle k (∑ i ∈ I, b i) = ∑ i ∈ I, FG.angle k (b i) := by
  classical
  refine Finset.induction_on I ?_ ?_
  · simp [FG.angle_zero_right]
  · intro a s ha ih
    rw [Finset.sum_insert ha, FG.angle_add_right, ih, Finset.sum_insert ha]

lemma zmodChar_finset_sum (s : Finset (Fin n)) (f : Fin n → ZMod Q) :
    zmodChar Q (∑ i ∈ s, f i) = ∏ i ∈ s, zmodChar Q (f i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [zmodChar_zero]
  · intro a t ha ih
    rw [Finset.sum_insert ha, zmodChar_add, ih, Finset.prod_insert ha]

/-- **Exact Finite Fourier Inversion (eq. 4.3):**
for any finite abelian `FourierGroup G Q`,
`|G| * V_rho = sum_{k : G} J_rho(k)` (equivalently `V_rho = |G|^{-1} sum_k J_rho(k)`). -/
theorem fourier_inversion_checksum (FG : FourierGroup G Q) (b : Fin n → G)
    (φ : Fin n → ZMod Q) (ρ : G) :
    (Fintype.card G : ℂ) * binChecksum b φ ρ = ∑ k : G, fourierIntegrand FG b φ ρ k := by
  have hexpand : ∀ k : G,
      fourierIntegrand FG b φ ρ k =
      ∑ I : Finset (Fin n),
        subsetPhaseChar φ I * zmodChar Q (FG.angle k ((∑ i ∈ I, b i) - ρ)) := by
    intro k
    unfold fourierIntegrand
    have hprod : ∏ i : Fin n, ((1 : ℂ) + zmodChar Q (shiftedAngle FG b φ k i)) =
        ∑ I : Finset (Fin n), ∏ i ∈ I, zmodChar Q (shiftedAngle FG b φ k i) := by
      have hcomm : ∀ i : Fin n, (1 : ℂ) + zmodChar Q (shiftedAngle FG b φ k i) =
          zmodChar Q (shiftedAngle FG b φ k i) + 1 := fun i => add_comm _ _
      simp_rw [hcomm]
      have h := Finset.prod_add (fun i : Fin n => zmodChar Q (shiftedAngle FG b φ k i))
        (fun _ : Fin n => (1 : ℂ)) Finset.univ
      simpa [Finset.powerset_univ] using h
    rw [hprod, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    unfold shiftedAngle subsetPhaseChar
    simp_rw [zmodChar_add, Finset.prod_mul_distrib]
    have hprod_b : ∏ i ∈ I, zmodChar Q (FG.angle k (b i)) =
        zmodChar Q (FG.angle k (∑ i ∈ I, b i)) := by
      rw [fourierGroup_angle_sum, zmodChar_finset_sum]
    rw [hprod_b, sub_eq_add_neg, FG.angle_add_right, zmodChar_add]
    ring
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  unfold binChecksum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [← Finset.mul_sum, FG.sum_char_eq]
  by_cases hI : (∑ i ∈ I, b i) = ρ
  · simp [hI, mul_comm]
  · have hsub : (∑ i ∈ I, b i) - ρ ≠ 0 := sub_ne_zero.mpr hI
    simp [hI, hsub]

omit [NeZero Q] in
/-- **Exact Magnitude-Squared Factorization (eq. 4.4):**
`‖J_rho(k)‖^2 = prod_{i : Fin n} (2 + 2 cos(2 * pi * x_i(k).val / Q))`. -/
theorem norm_sq_fourierIntegrand (FG : FourierGroup G Q) (b : Fin n → G)
    (φ : Fin n → ZMod Q) (ρ : G) (k : G) :
    ‖fourierIntegrand FG b φ ρ k‖ ^ 2 =
    ∏ i : Fin n,
      (2 + 2 * Real.cos (2 * Real.pi * ((shiftedAngle FG b φ k i).val : ℝ) / (Q : ℝ))) := by
  unfold fourierIntegrand
  rw [norm_mul, zmodChar_norm, one_mul, norm_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact norm_sq_one_add_zmodChar Q (shiftedAngle FG b φ k i)

end FourierInversion

/-! ### Part 3: Independent Product Measure, Chebyshev Concentration & Change of Measure -/

section ProductExpectation

variable {Q n : ℕ} [NeZero Q]

/-- Uniform finite expectation over `(Fin n -> ZMod Q)`. -/
noncomputable def unifExp (f : (Fin n → ZMod Q) → ℝ) : ℝ :=
  (∑ x : Fin n → ZMod Q, f x) / ((Q : ℝ) ^ n)

lemma unifExp_def (f : (Fin n → ZMod Q) → ℝ) :
    unifExp f = (∑ x : Fin n → ZMod Q, f x) / ((Q : ℝ) ^ n) := by rfl

lemma card_pi_zmod (n Q : ℕ) [NeZero Q] :
    (Fintype.card (Fin n → ZMod Q) : ℝ) = (Q : ℝ) ^ n := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  push_cast; rfl

/-- Product expectation over independent coordinates `x_i ~ p_i` on `ZMod Q`
(where `p_i : ZMod Q -> R` satisfies `p_i >= 0` and `(1/Q) sum_w p_i(w) = 1`). -/
noncomputable def prodExp (p : Fin n → ZMod Q → ℝ) (f : (Fin n → ZMod Q) → ℝ) : ℝ :=
  ∑ x : Fin n → ZMod Q, (∏ i : Fin n, p i (x i) / (Q : ℝ)) * f x

lemma prodExp_def (p : Fin n → ZMod Q → ℝ) (f : (Fin n → ZMod Q) → ℝ) :
    prodExp p f = ∑ x : Fin n → ZMod Q, (∏ i : Fin n, p i (x i) / (Q : ℝ)) * f x := by rfl

/-- Product-of-sums factorization on `Fin n -> ZMod Q`. -/
lemma sum_pi_prod (g : Fin n → ZMod Q → ℝ) :
    ∑ x : Fin n → ZMod Q, ∏ i : Fin n, g i (x i) =
    ∏ i : Fin n, ∑ w : ZMod Q, g i w := by
  simpa using (Fintype.prod_sum g).symm

/-- Exact product expectation of a product function `prod_i h_i(x_i)`. -/
lemma prodExp_prod (p h : Fin n → ZMod Q → ℝ) :
    prodExp p (fun x => ∏ i : Fin n, h i (x i)) =
    ∏ i : Fin n, ((∑ w : ZMod Q, p i w * h i w) / (Q : ℝ)) := by
  unfold prodExp
  have hterm : ∀ x : Fin n → ZMod Q,
      (∏ i : Fin n, p i (x i) / (Q : ℝ)) * (∏ i : Fin n, h i (x i)) =
      ∏ i : Fin n, (p i (x i) * h i (x i) / (Q : ℝ)) := fun x => by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    ring
  simp_rw [hterm]
  rw [sum_pi_prod (g := fun i w => p i w * h i w / (Q : ℝ))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.sum_div]

/-- Uniform expectation of a product function `prod_i h_i(x_i)`. -/
lemma unifExp_prod (h : Fin n → ZMod Q → ℝ) :
    unifExp (fun x => ∏ i : Fin n, h i (x i)) =
    ∏ i : Fin n, ((∑ w : ZMod Q, h i w) / (Q : ℝ)) := by
  unfold unifExp
  rw [sum_pi_prod, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Translation invariance of uniform expectation over `Fin n -> ZMod Q` (phase averaging). -/
lemma unifExp_shift (s : Fin n → ZMod Q) (f : (Fin n → ZMod Q) → ℝ) :
    unifExp (fun φ => f (fun i => φ i + s i)) = unifExp f := by
  unfold unifExp
  congr 1
  exact Fintype.sum_equiv (Equiv.addRight s) _ _ (fun _ => rfl)

/-- **Exact Finite Expectation Identity `E[2^S] = 1` (eq. 4.14a):**
if `f_Q >= 0` has `(1/Q) sum_w f_Q(w) = 1`, then `unifExp (fun x => prod_i f_Q(x_i)) = 1`. -/
theorem unifExp_prod_eq_one {fQ : ZMod Q → ℝ}
    (havg : (∑ w : ZMod Q, fQ w) / (Q : ℝ) = 1) :
    unifExp (fun x : Fin n → ZMod Q => ∏ i : Fin n, fQ (x i)) = 1 := by
  rw [unifExp_prod]
  simp [havg]

/-- **Exact Joint Phase-Shift Identity `E_{phi, theta}[2^{S_h + S_l}] = 1` (eq. 4.14b):**
for any fixed shifts `s : Fin n -> ZMod Q` and densities `f_Q, g_Q` averaging to `1` on `ZMod Q`,
the double uniform average over `(phi, theta)` of `prod_i f_Q(phi_i + s_i + theta_i) * g_Q(theta_i)`
equals `1` identically. -/
theorem joint_phase_shift_exp_eq_one {fQ gQ : ZMod Q → ℝ}
    (hf : (∑ w : ZMod Q, fQ w) / (Q : ℝ) = 1)
    (hg : (∑ w : ZMod Q, gQ w) / (Q : ℝ) = 1)
    (s : Fin n → ZMod Q) :
    unifExp (fun θ : Fin n → ZMod Q =>
      unifExp (fun φ : Fin n → ZMod Q =>
        ∏ i : Fin n, (fQ (φ i + s i + θ i) * gQ (θ i)))) = 1 := by
  have hinner : ∀ θ : Fin n → ZMod Q,
      unifExp (fun φ : Fin n → ZMod Q =>
        ∏ i : Fin n, (fQ (φ i + s i + θ i) * gQ (θ i))) =
      ∏ i : Fin n, gQ (θ i) := by
    intro θ
    have hpull : ∀ φ : Fin n → ZMod Q,
        (∏ i : Fin n, (fQ (φ i + s i + θ i) * gQ (θ i))) =
        (∏ i : Fin n, gQ (θ i)) * (∏ i : Fin n, fQ (φ i + (s i + θ i))) := fun φ => by
      rw [Finset.prod_mul_distrib, mul_comm]
      refine congrArg _ (Finset.prod_congr rfl fun i _ => ?_)
      rw [add_assoc]
    simp_rw [hpull]
    unfold unifExp
    rw [← Finset.mul_sum, mul_div_assoc]
    have hshift :
        (∑ φ : Fin n → ZMod Q, ∏ i : Fin n, fQ (φ i + (s i + θ i))) / ((Q : ℝ) ^ n) = 1 := by
      have hsh := unifExp_shift (fun i => s i + θ i)
        (fun y : Fin n → ZMod Q => ∏ i : Fin n, fQ (y i))
      rw [unifExp_prod_eq_one hf] at hsh
      exact hsh
    rw [hshift, mul_one]
  simp_rw [hinner]
  exact unifExp_prod_eq_one hg

/-- Marginal expectation of a single-coordinate function `h(x_j)` under `prodExp p`. -/
lemma prodExp_coord {p : Fin n → ZMod Q → ℝ}
    (hp_avg : ∀ i, (∑ w : ZMod Q, p i w) / (Q : ℝ) = 1)
    (j : Fin n) (h : ZMod Q → ℝ) :
    prodExp p (fun x => h (x j)) = (∑ w : ZMod Q, p j w * h w) / (Q : ℝ) := by
  have hrew : ∀ x : Fin n → ZMod Q,
      h (x j) = ∏ i : Fin n, (if i = j then h (x i) else 1) := fun x => by
    rw [Finset.prod_ite_eq']
    simp
  simp_rw [hrew]
  rw [prodExp_prod (h := fun i w => if i = j then h w else 1)]
  have hterm : ∀ i : Fin n,
      (∑ w : ZMod Q, p i w * (if i = j then h w else 1)) / (Q : ℝ) =
      if i = j then (∑ w : ZMod Q, p j w * h w) / (Q : ℝ) else 1 := fun i => by
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, hp_avg i]
  simp_rw [hterm, Finset.prod_ite_eq']
  simp

/-- Cross-coordinate expectation `E[h_j(x_j) * h_k(x_k)] = E[h_j] * E[h_k]` for `j != k`. -/
lemma prodExp_two_coords {p : Fin n → ZMod Q → ℝ}
    (hp_avg : ∀ i, (∑ w : ZMod Q, p i w) / (Q : ℝ) = 1)
    {j k : Fin n} (hjk : j ≠ k) (hj hk : ZMod Q → ℝ) :
    prodExp p (fun x => hj (x j) * hk (x k)) =
    ((∑ w : ZMod Q, p j w * hj w) / (Q : ℝ)) *
    ((∑ w : ZMod Q, p k w * hk w) / (Q : ℝ)) := by
  have hrew : ∀ x : Fin n → ZMod Q,
      hj (x j) * hk (x k) =
      ∏ i : Fin n, (if i = j then hj (x i) else if i = k then hk (x i) else 1) := fun x => by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [↓reduceIte]
    congr 1
    rw [Finset.prod_eq_single k]
    · simp [hjk.symm]
    · intro i hi hik
      have hij : i ≠ j := (Finset.mem_erase.mp hi).1
      simp [hij, hik]
    · intro hk_not
      exfalso; exact hk_not (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩)
  simp_rw [hrew]
  rw [prodExp_prod (h := fun i w => if i = j then hj w else if i = k then hk w else 1)]
  have hterm : ∀ i : Fin n,
      (∑ w : ZMod Q, p i w * (if i = j then hj w else if i = k then hk w else 1)) / (Q : ℝ) =
      if i = j then (∑ w : ZMod Q, p j w * hj w) / (Q : ℝ)
      else if i = k then (∑ w : ZMod Q, p k w * hk w) / (Q : ℝ) else 1 := fun i => by
    by_cases hij : i = j
    · subst hij; simp
    · by_cases hik : i = k
      · subst hik; simp [hij]
      · simp [hij, hik, hp_avg i]
  simp_rw [hterm]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  simp only [↓reduceIte]
  congr 1
  rw [Finset.prod_eq_single k]
  · simp [hjk.symm]
  · intro i hi hik
    have hij : i ≠ j := (Finset.mem_erase.mp hi).1
    simp [hij, hik]
  · intro hk_not
    exfalso; exact hk_not (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩)

/-- **Independent Bounded-Coordinate Variance Bound (`Var(sum X_i) <= sum B^2`):**
for independent coordinates `x_i ~ p_i` on `ZMod Q` and centered bounded functions `|g_i| <= B`,
`E[(sum_i g_i(x_i))^2] <= n * B^2`. -/
theorem prodExp_sum_sq_le {p : Fin n → ZMod Q → ℝ}
    (hp_nn : ∀ i w, 0 ≤ p i w)
    (hp_avg : ∀ i, (∑ w : ZMod Q, p i w) / (Q : ℝ) = 1)
    (g : Fin n → ZMod Q → ℝ)
    (hmean : ∀ i, (∑ w : ZMod Q, p i w * g i w) / (Q : ℝ) = 0)
    {B : ℝ} (hbd : ∀ i w, |g i w| ≤ B) :
    prodExp p (fun x => (∑ i : Fin n, g i (x i)) ^ 2) ≤ (n : ℝ) * B ^ 2 := by
  have hsq : ∀ x : Fin n → ZMod Q,
      (∑ i : Fin n, g i (x i)) ^ 2 =
      ∑ j : Fin n, ∑ k : Fin n, g j (x j) * g k (x k) := fun x => by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
  have hlin : prodExp p (fun x => (∑ i : Fin n, g i (x i)) ^ 2) =
      ∑ j : Fin n, ∑ k : Fin n, prodExp p (fun x => g j (x j) * g k (x k)) := by
    simp_rw [hsq]
    unfold prodExp
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
  rw [hlin]
  have hoff : ∀ j : Fin n,
      ∑ k : Fin n, prodExp p (fun x => g j (x j) * g k (x k)) =
      prodExp p (fun x => (g j (x j)) ^ 2) := fun j => by
    rw [Finset.sum_eq_single j]
    · simp only [sq]
    · intro k _ hkj
      rw [prodExp_two_coords hp_avg hkj.symm, hmean j, zero_mul]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  simp_rw [hoff]
  have hdiag : ∀ j : Fin n, prodExp p (fun x => (g j (x j)) ^ 2) ≤ B ^ 2 := fun j => by
    rw [prodExp_coord hp_avg j (fun w => (g j w) ^ 2)]
    have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (NeZero.pos Q)
    calc
      (∑ w : ZMod Q, p j w * (g j w) ^ 2) / (Q : ℝ)
          ≤ (∑ w : ZMod Q, p j w * B ^ 2) / (Q : ℝ) := by
            refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun w _ => ?_) hQpos.le
            refine mul_le_mul_of_nonneg_left ?_ (hp_nn j w)
            rw [← sq_abs (g j w)]
            exact pow_le_pow_left₀ (abs_nonneg _) (hbd j w) 2
      _ = ((∑ w : ZMod Q, p j w) / (Q : ℝ)) * B ^ 2 := by
            rw [← Finset.sum_mul, mul_div_right_comm]
      _ = B ^ 2 := by rw [hp_avg j, one_mul]
  calc
    ∑ j : Fin n, prodExp p (fun x => (g j (x j)) ^ 2)
        ≤ ∑ _j : Fin n, B ^ 2 := Finset.sum_le_sum fun j _ => hdiag j
    _ = (n : ℝ) * B ^ 2 := by simp

/-- Markov inequality for a nonnegative function under `prodExp p`. -/
lemma prodExp_markov {p : Fin n → ZMod Q → ℝ}
    (hp_nn : ∀ i w, 0 ≤ p i w)
    (E : Finset (Fin n → ZMod Q)) (f : (Fin n → ZMod Q) → ℝ)
    (hf_nn : ∀ x, 0 ≤ f x) {t : ℝ} (ht : 0 < t)
    (hE : ∀ x ∈ E, t ≤ f x) :
    prodExp p (fun x => if x ∈ E then 1 else 0) ≤ prodExp p f / t := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (NeZero.pos Q)
  rw [le_div_iff₀ ht]
  unfold prodExp
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  have hw_nn : 0 ≤ ∏ i : Fin n, p i (x i) / (Q : ℝ) :=
    Finset.prod_nonneg fun i _ => div_nonneg (hp_nn i (x i)) hQpos.le
  by_cases hx : x ∈ E
  · simp only [hx, ↓reduceIte, mul_one]
    exact mul_le_mul_of_nonneg_left (hE x hx) hw_nn
  · simp only [hx, ↓reduceIte, mul_zero, zero_mul]
    exact mul_nonneg hw_nn (hf_nn x)

/-- **Finite Radon-Nikodym Change of Measure (Lemma 4.2(i) core):**
for any positive tilting densities `p_i : ZMod Q -> R` and any event `E subseteq (Fin n -> ZMod Q)`
on which `sum_i log_2(p_i(x_i)) <= D_cap`, the uniform probability of `E` satisfies
`unifExp (1_E) >= 2^{-D_cap} * prodExp p (1_E)`. -/
theorem change_of_measure_lower_bound {p : Fin n → ZMod Q → ℝ}
    (hp_pos : ∀ i w, 0 < p i w)
    (E : Finset (Fin n → ZMod Q)) {D_cap : ℝ}
    (hcap : ∀ x ∈ E, ∑ i : Fin n, Real.logb 2 (p i (x i)) ≤ D_cap) :
    (2 : ℝ) ^ (-D_cap) * prodExp p (fun x => if x ∈ E then 1 else 0) ≤
    unifExp (fun x => if x ∈ E then 1 else 0) := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (NeZero.pos Q)
  unfold prodExp unifExp
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hx : x ∈ E
  · simp only [hx, ↓reduceIte, mul_one]
    have hprod_eq : ∏ i : Fin n, p i (x i) =
        (2 : ℝ) ^ (∑ i : Fin n, Real.logb 2 (p i (x i))) := by
      rw [Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
      refine Finset.prod_congr rfl fun i _ => ?_
      exact (Real.rpow_logb (by norm_num) (by norm_num) (hp_pos i (x i))).symm
    have hprod_div : ∏ i : Fin n, p i (x i) / (Q : ℝ) =
        (∏ i : Fin n, p i (x i)) / (Q : ℝ) ^ n := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hprod_div, hprod_eq, mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ (pow_nonneg hQpos.le n)
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    have hle : -D_cap + ∑ i : Fin n, Real.logb 2 (p i (x i)) ≤ 0 := by linarith [hcap x hx]
    calc
      (2 : ℝ) ^ (-D_cap + ∑ i : Fin n, Real.logb 2 (p i (x i)))
          ≤ (2 : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
      _ = 1 := Real.rpow_zero 2
  · simp [hx]

end ProductExpectation

/-! ### Part 4: Match Multiplicity, Importance Sampling & Conditional MSE (eqs. 4.15-4.25) -/

section ImportanceSampling

variable {G H L Bkt : Type*} [Fintype G] [DecidableEq G]
  [DecidableEq H] [DecidableEq L] [DecidableEq Bkt]

omit [DecidableEq Bkt] in
/-- **Exact Match Multiplicity Identity (eqs. 4.15-4.16):**
if `buckets : Finset Bkt` has left lists `A : Bkt -> Finset H` and right lists `B : Bkt -> Finset L`
whose products `A nu x B nu` are pairwise disjoint, and `comb : H x L -> G` maps pairs to freqs,
then `sum_{nu in buckets} |A nu| * |B nu| = sum_{k : G} mu(k)` where `mu(k)` counts matching pairs
mapping to `k`. -/
theorem match_multiplicity_identity
    (buckets : Finset Bkt) (A : Bkt → Finset H) (B : Bkt → Finset L)
    (hdisj : (buckets : Set Bkt).PairwiseDisjoint (fun ν => A ν ×ˢ B ν))
    (comb : H × L → G) :
    let matchSet : Finset (H × L) := buckets.biUnion (fun ν => A ν ×ˢ B ν)
    let mu : G → ℕ := fun k => (matchSet.filter (fun p => comb p = k)).card
    ∑ ν ∈ buckets, (A ν).card * (B ν).card = ∑ k : G, mu k := by
  intro matchSet mu
  have hcard1 : matchSet.card = ∑ ν ∈ buckets, (A ν).card * (B ν).card := by
    rw [Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun ν _ => Finset.card_product (A ν) (B ν)
  have hcard2 : ∑ k : G, mu k = matchSet.card := by
    dsimp only [mu]
    have h := Finset.sum_card_fiberwise_eq_card_filter
      (s := matchSet) (t := (Finset.univ : Finset G))
      (g := comb)
    simpa using h
  omega

/-- Single-sample inverse-multiplicity estimator on a matching pair `m` hitting `k = comb m`. -/
noncomputable def invMultSample {M : Type*} (comb : M → G) (J : G → ℂ)
    (mu : G → ℕ) (L_pi : ℕ) (m : M) : ℂ :=
  ((L_pi : ℂ) / ((Fintype.card G : ℂ) * (mu (comb m) : ℂ))) * J (comb m)

/-- **Exact Unbiasedness of Inverse-Multiplicity Importance Sampling (eq. 4.19):**
drawing `m` uniformly from `matchSet` (with `|matchSet| = L_pi > 0`), the expected value of
`invMultSample` equals `|G|^{-1} sum_{k in covered} J(k)`. -/
theorem invMultSample_unbiased {M : Type*}
    (matchSet : Finset M) (comb : M → G) (J : G → ℂ)
    (hpos : 0 < matchSet.card) :
    let mu : G → ℕ := fun k => (matchSet.filter (fun m => comb m = k)).card
    let covered : Finset G := Finset.univ.filter (fun k => 0 < mu k)
    (∑ m ∈ matchSet, invMultSample comb J mu matchSet.card m) / (matchSet.card : ℂ) =
    (∑ k ∈ covered, J k) / (Fintype.card G : ℂ) := by
  classical
  intro mu covered
  have hLne : (matchSet.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  rw [← Finset.sum_fiberwise_of_maps_to (g := comb) (t := (Finset.univ : Finset G))
    (fun _ _ => Finset.mem_univ _)]
  have hfiber : ∀ k : G,
      ∑ m ∈ matchSet.filter (fun m => comb m = k), invMultSample comb J mu matchSet.card m =
      if 0 < mu k then ((matchSet.card : ℂ) / (Fintype.card G : ℂ)) * J k else 0 := by
    intro k
    have hconst : ∀ m ∈ matchSet.filter (fun m => comb m = k),
        invMultSample comb J mu matchSet.card m =
        ((matchSet.card : ℂ) / ((Fintype.card G : ℂ) * (mu k : ℂ))) * J k := by
      intro m hm
      have hcm : comb m = k := (Finset.mem_filter.mp hm).2
      simp [invMultSample, hcm]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    change (mu k : ℂ) * (((matchSet.card : ℂ) / ((Fintype.card G : ℂ) * (mu k : ℂ))) * J k) = _
    by_cases hk : 0 < mu k
    · have hkne : (mu k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
      simp only [hk, ↓reduceIte]
      field_simp [hkne]
    · have hk0 : mu k = 0 := by omega
      simp [hk0]
  simp_rw [hfiber]
  rw [← Finset.sum_filter]
  change (∑ k ∈ covered, ((matchSet.card : ℂ) / (Fintype.card G : ℂ)) * J k) /
    (matchSet.card : ℂ) = _
  rw [← Finset.mul_sum]
  field_simp [hLne]

/-- **Exact I.I.D. Sample-Mean Complex MSE Identity:**
for `N_s >= 1` independent uniform draws `s : Fin N_s -> M` from a nonempty finite set `matches`,
the average squared error `E[‖(1/N_s) sum_j Z(s_j) - mean(Z)‖^2]` is
`(1/N_s) * Var(Z) <= (1/N_s) * E[‖Z‖^2]`. -/
theorem iid_sample_mean_mse_le {M : Type*} [Fintype M]
    (Z : M → ℂ) (N_s : ℕ) (hN : 0 < N_s) (hM : 0 < Fintype.card M) :
    let meanZ : ℂ := (∑ m : M, Z m) / (Fintype.card M : ℂ)
    (∑ s : Fin N_s → M, ‖(∑ j : Fin N_s, Z (s j)) / (N_s : ℂ) - meanZ‖ ^ 2) /
      ((Fintype.card M : ℝ) ^ N_s) ≤
    ((∑ m : M, ‖Z m‖ ^ 2) / (Fintype.card M : ℝ)) / (N_s : ℝ) := by
  classical
  intro meanZ
  set cM : ℝ := (Fintype.card M : ℝ)
  have hcM : 0 < cM := Nat.cast_pos.mpr hM
  have hNR : (0 : ℝ) < (N_s : ℝ) := Nat.cast_pos.mpr hN
  have hNC : (N_s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  set Y : M → ℂ := fun m => Z m - meanZ
  have hYmean : ∑ m : M, Y m = 0 := by
    dsimp only [Y, meanZ]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcMC : (Fintype.card M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    field_simp [hcMC]
    ring
  have hdiff : ∀ s : Fin N_s → M,
      ‖(∑ j : Fin N_s, Z (s j)) / (N_s : ℂ) - meanZ‖ ^ 2 =
      ((∑ j : Fin N_s, ∑ k : Fin N_s, (Y (s j) * star (Y (s k))).re) / (N_s : ℝ) ^ 2) := by
    intro s
    have h1 : (∑ j : Fin N_s, Z (s j)) / (N_s : ℂ) - meanZ =
        (∑ j : Fin N_s, Y (s j)) / (N_s : ℂ) := by
      dsimp only [Y]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp [hNC]
    rw [h1, norm_div, Complex.norm_natCast, div_pow]
    congr 1
    have hns : ((‖∑ j : Fin N_s, Y (s j)‖ ^ 2 : ℝ) : ℂ) =
        (∑ j : Fin N_s, Y (s j)) * star (∑ j : Fin N_s, Y (s j)) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hre := congrArg Complex.re hns
    simp only [Complex.ofReal_re] at hre
    rw [hre, star_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Complex.re_sum]
  simp_rw [hdiff, ← Finset.sum_div]
  rw [div_div, mul_comm ((N_s : ℝ) ^ 2), ← div_div]
  have hcomm :
      ∑ s : Fin N_s → M, ∑ j : Fin N_s, ∑ k : Fin N_s, (Y (s j) * star (Y (s k))).re =
      ∑ j : Fin N_s, ∑ k : Fin N_s, ∑ s : Fin N_s → M, (Y (s j) * star (Y (s k))).re := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
  rw [hcomm]
  have hoff : ∀ j : Fin N_s,
      ∑ k : Fin N_s, ∑ s : Fin N_s → M, (Y (s j) * star (Y (s k))).re =
      (Fintype.card M : ℝ) ^ (N_s - 1) * ∑ m : M, ‖Y m‖ ^ 2 := by
    intro j
    rw [Finset.sum_eq_single j]
    · have hdiag : ∀ s : Fin N_s → M, (Y (s j) * star (Y (s j))).re = ‖Y (s j)‖ ^ 2 := fun s => by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      simp_rw [hdiag]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun s : Fin N_s → M => s j)
        (t := (Finset.univ : Finset M)) (fun _ _ => Finset.mem_univ _)]
      have hfib : ∀ m : M,
          ∑ s ∈ Finset.univ.filter (fun s : Fin N_s → M => s j = m), ‖Y (s j)‖ ^ 2 =
          (Fintype.card M : ℝ) ^ (N_s - 1) * ‖Y m‖ ^ 2 := by
        intro m
        have hval : ∀ s ∈ Finset.univ.filter (fun s : Fin N_s → M => s j = m),
            ‖Y (s j)‖ ^ 2 = ‖Y m‖ ^ 2 := fun s hs => by
          rw [(Finset.mem_filter.mp hs).2]
        rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
        congr 1
        have hcard : (Finset.univ.filter (fun s : Fin N_s → M => s j = m)).card =
            (Fintype.card M) ^ (N_s - 1) := by
          have heq : {s : Fin N_s → M // s j = m} ≃
              ({i : Fin N_s // i ∈ Finset.univ.erase j} → M) :=
            { toFun := fun s i => s.1 i.1
              invFun := fun f =>
                ⟨fun i => if hi : i = j then m
                  else f ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩, by simp⟩
              left_inv := fun ⟨s, hs⟩ => Subtype.ext <| funext fun i => by
                by_cases hi : i = j
                · subst hi; simp [hs]
                · simp [hi]
              right_inv := fun f => funext fun ⟨i, hi⟩ => by
                have hij : i ≠ j := (Finset.mem_erase.mp hi).1
                simp [hij] }
          rw [← Fintype.card_subtype, Fintype.card_congr heq, Fintype.card_fun,
            Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ j),
            Finset.card_univ, Fintype.card_fin]
        exact_mod_cast hcard
      simp_rw [hfib, ← Finset.mul_sum]
    · intro k _ hkj
      have hzero : ∑ s : Fin N_s → M, Y (s j) * star (Y (s k)) = 0 := by
        have hfactor : ∀ s : Fin N_s → M,
            Y (s j) * star (Y (s k)) =
            ∏ i : Fin N_s,
              (if i = j then Y (s i) else if i = k then star (Y (s i)) else 1) := fun s => by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
          simp only [↓reduceIte]
          congr 1
          rw [Finset.prod_eq_single k]
          · simp [hkj]
          · intro i hi hik
            have hij : i ≠ j := (Finset.mem_erase.mp hi).1
            simp [hij, hik]
          · intro hk_not
            exfalso; exact hk_not (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩)
        simp_rw [hfactor]
        rw [(Fintype.prod_sum (fun i (m : M) =>
          if i = j then Y m else if i = k then star (Y m) else (1 : ℂ))).symm]
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hYmean])
      rw [← Complex.re_sum, hzero, Complex.zero_re]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  simp_rw [hoff]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hvar_le : ∑ m : M, ‖Y m‖ ^ 2 ≤ ∑ m : M, ‖Z m‖ ^ 2 := by
    have hident : ∑ m : M, ‖Z m‖ ^ 2 =
        (∑ m : M, ‖Y m‖ ^ 2) + (Fintype.card M : ℝ) * ‖meanZ‖ ^ 2 := by
      have hterm : ∀ m : M, ‖Z m‖ ^ 2 =
          ‖Y m‖ ^ 2 + ‖meanZ‖ ^ 2 + 2 * (Y m * star meanZ).re := fun m => by
        have hZ : Z m = Y m + meanZ := by dsimp only [Y]; ring
        rw [hZ]
        have hns : ((‖Y m + meanZ‖ ^ 2 : ℝ) : ℂ) = (Y m + meanZ) * star (Y m + meanZ) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hre := congrArg Complex.re hns
        simp only [Complex.ofReal_re] at hre
        rw [hre, star_add]
        have h1 : (Y m * star (Y m)).re = ‖Y m‖ ^ 2 := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
        have h2 : (meanZ * star meanZ).re = ‖meanZ‖ ^ 2 := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
        have h3 : (meanZ * star (Y m)).re = (Y m * star meanZ).re := by
          have : star (Y m * star meanZ) = meanZ * star (Y m) := by simp [mul_comm]
          rw [← this, Complex.star_def, Complex.conj_re]
        have hexp : ((Y m + meanZ) * (star (Y m) + star meanZ)).re =
            (Y m * star (Y m)).re + (Y m * star meanZ).re +
            (meanZ * star (Y m)).re + (meanZ * star meanZ).re := by
          have hmul : (Y m + meanZ) * (star (Y m) + star meanZ) =
              Y m * star (Y m) + Y m * star meanZ +
              meanZ * star (Y m) + meanZ * star meanZ := by ring
          rw [hmul, Complex.add_re, Complex.add_re, Complex.add_re]
        linarith
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.re_sum,
        ← Finset.sum_mul, hYmean, zero_mul, Complex.zero_re, mul_zero, add_zero,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hnn : 0 ≤ (Fintype.card M : ℝ) * ‖meanZ‖ ^ 2 := by positivity
    linarith
  have hpow : cM ^ N_s = cM * cM ^ (N_s - 1) := by
    cases N_s with
    | zero => omega
    | succ k => simp [pow_succ']
  have hcM_pow_pos : 0 < cM ^ (N_s - 1) := pow_pos hcM _
  calc
    ((N_s : ℝ) * (cM ^ (N_s - 1) * ∑ m : M, ‖Y m‖ ^ 2)) / cM ^ N_s / (N_s : ℝ) ^ 2
        = ((∑ m : M, ‖Y m‖ ^ 2) / cM) / (N_s : ℝ) := by
          rw [hpow]
          field_simp [hcM.ne', hcM_pow_pos.ne', hNR.ne']
    _ ≤ ((∑ m : M, ‖Z m‖ ^ 2) / cM) / (N_s : ℝ) := by
          refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hvar_le hcM.le) hNR.le

/-- **Conditional MSE Bound for Inverse-Multiplicity Importance Sampling (eq. 4.20):**
for `N_s >= 1` i.i.d. uniform draws from `matches` (`|matches| = L_pi > 0`), the conditional MSE
of the inverse-multiplicity estimator is at most
`(1 / (N_s * |G|^2)) * sum_{k in covered} (L_pi / mu(k)) * ‖J(k)‖^2`. -/
theorem conditional_mse_bound {M : Type*}
    (matchSet : Finset M) (comb : M → G) (J : G → ℂ)
    (N_s : ℕ) (hN : 0 < N_s) (hpos : 0 < matchSet.card) (hG : 0 < Fintype.card G) :
    let mu : G → ℕ := fun k => (matchSet.filter (fun m => comb m = k)).card
    let covered : Finset G := Finset.univ.filter (fun k => 0 < mu k)
    let V_cov : ℂ := (∑ k ∈ covered, J k) / (Fintype.card G : ℂ)
    (∑ s : Fin N_s → {m // m ∈ matchSet},
      ‖(∑ j : Fin N_s, invMultSample comb J mu matchSet.card (s j).1) / (N_s : ℂ) - V_cov‖ ^ 2) /
      ((matchSet.card : ℝ) ^ N_s) ≤
    (1 / ((N_s : ℝ) * (Fintype.card G : ℝ) ^ 2)) *
      ∑ k ∈ covered, ((matchSet.card : ℝ) / (mu k : ℝ)) * ‖J k‖ ^ 2 := by
  classical
  intro mu covered V_cov
  have hcard_sub : Fintype.card {m // m ∈ matchSet} = matchSet.card := Fintype.card_coe matchSet
  have hsub_pos : 0 < Fintype.card {m // m ∈ matchSet} := by rwa [hcard_sub]
  set Z : {m // m ∈ matchSet} → ℂ := fun m => invMultSample comb J mu matchSet.card m.1
  have hmean :
      (∑ m : {m // m ∈ matchSet}, Z m) / (Fintype.card {m // m ∈ matchSet} : ℂ) = V_cov := by
    rw [hcard_sub]
    have hsum_att : ∑ m : {m // m ∈ matchSet}, Z m =
        ∑ m ∈ matchSet, invMultSample comb J mu matchSet.card m := by
      exact Finset.sum_coe_sort matchSet (fun m => invMultSample comb J mu matchSet.card m)
    rw [hsum_att]
    exact invMultSample_unbiased matchSet comb J hpos
  have hmse := iid_sample_mean_mse_le Z N_s hN hsub_pos
  rw [hmean, hcard_sub] at hmse
  refine hmse.trans_eq ?_
  have hsum_sq :
      ∑ m : {m // m ∈ matchSet}, ‖Z m‖ ^ 2 =
      ∑ k ∈ covered,
        ((matchSet.card : ℝ) ^ 2 / ((Fintype.card G : ℝ) ^ 2 * (mu k : ℝ))) * ‖J k‖ ^ 2 := by
    have hattach : ∑ m : {m // m ∈ matchSet}, ‖Z m‖ ^ 2 =
        ∑ m ∈ matchSet, ‖invMultSample comb J mu matchSet.card m‖ ^ 2 :=
      Finset.sum_coe_sort matchSet (fun m => ‖invMultSample comb J mu matchSet.card m‖ ^ 2)
    rw [hattach]
    rw [← Finset.sum_fiberwise_of_maps_to (g := comb) (t := (Finset.univ : Finset G))
      (fun _ _ => Finset.mem_univ _)]
    have hfib : ∀ k : G,
        ∑ m ∈ matchSet.filter (fun m => comb m = k), ‖invMultSample comb J mu matchSet.card m‖ ^ 2 =
        if 0 < mu k then
          ((matchSet.card : ℝ) ^ 2 / ((Fintype.card G : ℝ) ^ 2 * (mu k : ℝ))) * ‖J k‖ ^ 2
        else 0 := by
      intro k
      have hconst : ∀ m ∈ matchSet.filter (fun m => comb m = k),
          ‖invMultSample comb J mu matchSet.card m‖ ^ 2 =
          ((matchSet.card : ℝ) ^ 2 / ((Fintype.card G : ℝ) ^ 2 * (mu k : ℝ) ^ 2)) * ‖J k‖ ^ 2 := by
        intro m hm
        have hcm : comb m = k := (Finset.mem_filter.mp hm).2
        simp only [invMultSample, hcm, norm_mul, norm_div, Complex.norm_natCast, mul_pow, div_pow]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      change (mu k : ℝ) *
        (((matchSet.card : ℝ) ^ 2 / ((Fintype.card G : ℝ) ^ 2 * (mu k : ℝ) ^ 2)) * ‖J k‖ ^ 2) = _
      by_cases hk : 0 < mu k
      · have hkne : (mu k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
        simp only [hk, ↓reduceIte]
        field_simp [hkne]
      · have hk0 : mu k = 0 := by omega
        simp [hk0]
    simp_rw [hfib]
    rw [← Finset.sum_filter]
  rw [hsum_sq]
  have hLne : (matchSet.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hGne : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hG.ne'
  have hNne : (N_s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [Finset.mul_sum, Finset.sum_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  field_simp [hLne, hGne, hNne]

end ImportanceSampling

/-! ### Part 5: Pointwise Domination & Unconditional Phase Expectation (eqs. 4.24-4.25, Thm 4.1) -/

/-- Pointwise filtering domination (eq. 4.24, Regime 1):
if `u_Q : ZMod Q -> R` satisfies `sum_i u_Q(x_i) <= Delta * n + slack` and `c₁ >= 0`,
then `1 <= 2^{c₁ * slack} * prod_i 2^{c₁ * (Delta - u_Q(x_i))}`. -/
lemma pointwise_domination_regime1 {Q n : ℕ} (uQ : ZMod Q → ℝ) (x : Fin n → ZMod Q)
    {c₁ Delta slack : ℝ} (hc₁ : 0 ≤ c₁)
    (hu : ∑ i : Fin n, uQ (x i) ≤ Delta * (n : ℝ) + slack) :
    (1 : ℝ) ≤ (2 : ℝ) ^ (c₁ * slack) *
      ∏ i : Fin n, (2 : ℝ) ^ (c₁ * (Delta - uQ (x i))) := by
  rw [← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  have hexp : 0 ≤ c₁ * slack + ∑ i : Fin n, c₁ * (Delta - uQ (x i)) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hmul : 0 ≤ c₁ * (slack + ((n : ℝ) * Delta - ∑ i : Fin n, uQ (x i))) :=
      mul_nonneg hc₁ (by linarith)
    linarith
  calc
    (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) := (Real.rpow_zero 2).symm
    _ ≤ (2 : ℝ) ^ (c₁ * slack + ∑ i : Fin n, c₁ * (Delta - uQ (x i))) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp

/-- Pointwise filtering domination (eq. 4.24, Regime 2):
if `sum_i u_Q(x_i) - a * sum_i v_Q(x_i) <= slack` and `c₂ >= 0`,
then `1 <= 2^{c₂ * slack} * prod_i 2^{c₂ * (a * v_Q(x_i) - u_Q(x_i))}`. -/
lemma pointwise_domination_regime2 {Q n : ℕ} (uQ vQ : ZMod Q → ℝ) (x : Fin n → ZMod Q)
    {c₂ a slack : ℝ} (hc₂ : 0 ≤ c₂)
    (huv : (∑ i : Fin n, uQ (x i)) - a * (∑ i : Fin n, vQ (x i)) ≤ slack) :
    (1 : ℝ) ≤ (2 : ℝ) ^ (c₂ * slack) *
      ∏ i : Fin n, (2 : ℝ) ^ (c₂ * (a * vQ (x i) - uQ (x i))) := by
  rw [← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  have hexp : 0 ≤ c₂ * slack + ∑ i : Fin n, c₂ * (a * vQ (x i) - uQ (x i)) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hmul : 0 ≤ c₂ * (slack + (a * (∑ i : Fin n, vQ (x i)) - ∑ i : Fin n, uQ (x i))) :=
      mul_nonneg hc₂ (by linarith)
    linarith
  calc
    (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) := (Real.rpow_zero 2).symm
    _ ≤ (2 : ℝ) ^ (c₂ * slack + ∑ i : Fin n, c₂ * (a * vQ (x i) - uQ (x i))) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp

section PhaseAveraging

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
variable {Q n : ℕ} [NeZero Q]

/-- Finite-circle moment `M_Q(w) = (1/Q) sum_{x : ZMod Q} (2 + 2 cos(2 pi x / Q)) * 2^{w(x)}`. -/
noncomputable def finCircleMoment (Q : ℕ) [NeZero Q] (w : ZMod Q → ℝ) : ℝ :=
  (∑ x : ZMod Q,
    (2 + 2 * Real.cos (2 * Real.pi * (x.val : ℝ) / (Q : ℝ))) * (2 : ℝ) ^ (w x)) / (Q : ℝ)

lemma finCircleMoment_def (Q : ℕ) [NeZero Q] (w : ZMod Q → ℝ) :
    finCircleMoment Q w =
      (∑ x : ZMod Q,
        (2 + 2 * Real.cos (2 * Real.pi * (x.val : ℝ) / (Q : ℝ))) * (2 : ℝ) ^ (w x)) / (Q : ℝ) := by
  rfl

/-- **Unconditional Phase Expectation Factorization (eq. 4.25):**
for ANY fixed frequency `k : G`, target `rho : G`, and score function `w : ZMod Q -> R`,
averaging `‖J_rho(k)‖^2 * prod_i 2^{w(x_i(k))}` over uniform phases `phi : Fin n -> ZMod Q`
equals `(finCircleMoment Q w)^n` identically! -/
theorem phase_avg_weighted_integrand_eq (FG : FourierGroup G Q) (b : Fin n → G)
    (ρ : G) (k : G) (w : ZMod Q → ℝ) :
    unifExp (fun φ : Fin n → ZMod Q =>
      ‖fourierIntegrand FG b φ ρ k‖ ^ 2 * ∏ i : Fin n, (2 : ℝ) ^ (w (shiftedAngle FG b φ k i))) =
    (finCircleMoment Q w) ^ n := by
  set h : ZMod Q → ℝ := fun x =>
    (2 + 2 * Real.cos (2 * Real.pi * (x.val : ℝ) / (Q : ℝ))) * (2 : ℝ) ^ (w x)
  have hrew : ∀ φ : Fin n → ZMod Q,
      ‖fourierIntegrand FG b φ ρ k‖ ^ 2 * ∏ i : Fin n, (2 : ℝ) ^ (w (shiftedAngle FG b φ k i)) =
      ∏ i : Fin n, h (φ i + FG.angle k (b i)) := fun φ => by
    rw [norm_sq_fourierIntegrand, ← Finset.prod_mul_distrib]
    rfl
  simp_rw [hrew]
  have hsh := unifExp_shift (fun i => FG.angle k (b i))
    (fun y : Fin n → ZMod Q => ∏ i : Fin n, h (y i))
  rw [hsh, unifExp_prod (h := fun _ => h), Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rfl

/-- **Theorem 4.1 Core Unconditional MSE Bound (Unified for Additive & Multiplicative Groups):**
if on every frequency `k : G` the conditional MSE contribution under good event `G_good(phi)` is
dominated by `C_cap * ‖J_rho(k)‖^2 * prod_i 2^{w(x_i(k))}` where `finCircleMoment Q w <= 2^{mom_ub}`
and `|G| >= 2^{eta * n}`, then the unconditional phase-averaged MSE summed over `k : G` satisfies
`unifExp (fun phi => (1 / |G|^2) * sum_k bound(phi, k)) <= C_cap * 2^{(-eta + mom_ub) * n}`! -/
theorem checksum_unconditional_mse_bound (FG : FourierGroup G Q) (b : Fin n → G) (ρ : G)
    (w : ZMod Q → ℝ) {mom_ub eta C_cap : ℝ}
    (hC : 0 ≤ C_cap)
    (hmom_nn : 0 ≤ finCircleMoment Q w)
    (hmom : finCircleMoment Q w ≤ (2 : ℝ) ^ mom_ub)
    (hG_lb : (2 : ℝ) ^ (eta * (n : ℝ)) ≤ (Fintype.card G : ℝ))
    (term : (Fin n → ZMod Q) → G → ℝ)
    (hdom : ∀ φ k, term φ k ≤
      C_cap * (‖fourierIntegrand FG b φ ρ k‖ ^ 2 *
        ∏ i : Fin n, (2 : ℝ) ^ (w (shiftedAngle FG b φ k i)))) :
    unifExp (fun φ : Fin n → ZMod Q =>
      (1 / ((Fintype.card G : ℝ) ^ 2)) * ∑ k : G, term φ k) ≤
    C_cap * (2 : ℝ) ^ ((-eta + mom_ub) * (n : ℝ)) := by
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hG_lb
  have hQpos : (0 : ℝ) < (Q : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr (NeZero.pos Q)) n
  have hstep1 :
      unifExp (fun φ => (1 / ((Fintype.card G : ℝ) ^ 2)) * ∑ k : G, term φ k) ≤
      (1 / ((Fintype.card G : ℝ) ^ 2)) * ∑ k : G,
        C_cap * unifExp (fun φ =>
          ‖fourierIntegrand FG b φ ρ k‖ ^ 2 *
            ∏ i : Fin n, (2 : ℝ) ^ (w (shiftedAngle FG b φ k i))) := by
    unfold unifExp
    rw [← Finset.mul_sum, mul_div_assoc, Finset.sum_comm, Finset.sum_div]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by positivity)
    rw [← mul_div_assoc, Finset.mul_sum]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun φ _ => hdom φ k) hQpos.le
  refine hstep1.trans ?_
  simp_rw [phase_avg_weighted_integrand_eq]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcancel :
      (1 / ((Fintype.card G : ℝ) ^ 2)) *
        ((Fintype.card G : ℝ) * (C_cap * (finCircleMoment Q w) ^ n)) =
      C_cap * ((finCircleMoment Q w) ^ n / (Fintype.card G : ℝ)) := by
    field_simp [hGpos.ne']
  rw [hcancel]
  refine mul_le_mul_of_nonneg_left ?_ hC
  have hpow : (finCircleMoment Q w) ^ n ≤ (2 : ℝ) ^ (mom_ub * (n : ℝ)) := by
    calc
      (finCircleMoment Q w) ^ n ≤ ((2 : ℝ) ^ mom_ub) ^ n := pow_le_pow_left₀ hmom_nn hmom n
      _ = (2 : ℝ) ^ (mom_ub * (n : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    (finCircleMoment Q w) ^ n / (Fintype.card G : ℝ)
        ≤ (2 : ℝ) ^ (mom_ub * (n : ℝ)) / (2 : ℝ) ^ (eta * (n : ℝ)) :=
          div_le_div₀ (Real.rpow_nonneg (by norm_num) _) hpow
            (Real.rpow_pos_of_pos (by norm_num) _) hG_lb
    _ = (2 : ℝ) ^ ((-eta + mom_ub) * (n : ℝ)) := by
          rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
          congr 1; ring

/-- **Cauchy-Schwarz + Markov Pattern-Sum Error Bound (Theorem 4.1 assembly):**
if a finite family of `M_pat` pattern estimators `E_pi` satisfies
`E[‖E_pi - V_pi‖^2] <= mse_ub` for every `pi`, then for any threshold `eps_err > 0`,
`Pr[‖sum_pi (E_pi - V_pi)‖ >= eps_err] <= M_pat^2 * mse_ub / eps_err^2`. -/
theorem pattern_sum_error_markov {Ω Pat : Type*} [Fintype Ω] [Fintype Pat]
    (hΩ : 0 < Fintype.card Ω)
    (err : Ω → Pat → ℂ) {mse_ub eps_err : ℝ}
    (heps : 0 < eps_err)
    (hmse : ∀ π : Pat, (∑ ω : Ω, ‖err ω π‖ ^ 2) / (Fintype.card Ω : ℝ) ≤ mse_ub) :
    ((Finset.univ.filter (fun ω : Ω => eps_err ≤ ‖∑ π : Pat, err ω π‖)).card : ℝ) /
      (Fintype.card Ω : ℝ) ≤
    ((Fintype.card Pat : ℝ) ^ 2 * mse_ub) / eps_err ^ 2 := by
  classical
  have hΩpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr hΩ
  have hcs : ∀ ω : Ω, ‖∑ π : Pat, err ω π‖ ^ 2 ≤
      (Fintype.card Pat : ℝ) * ∑ π : Pat, ‖err ω π‖ ^ 2 := fun ω => by
    have htri : ‖∑ π : Pat, err ω π‖ ≤ ∑ π : Pat, ‖err ω π‖ := norm_sum_le _ _
    calc
      ‖∑ π : Pat, err ω π‖ ^ 2 ≤ (∑ π : Pat, ‖err ω π‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ = (∑ π : Pat, (1 : ℝ) * ‖err ω π‖) ^ 2 := by simp
      _ ≤ (∑ _π : Pat, (1 : ℝ) ^ 2) * (∑ π : Pat, ‖err ω π‖ ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) (fun π => ‖err ω π‖)
      _ = (Fintype.card Pat : ℝ) * ∑ π : Pat, ‖err ω π‖ ^ 2 := by simp
  have htot : (∑ ω : Ω, ‖∑ π : Pat, err ω π‖ ^ 2) / (Fintype.card Ω : ℝ) ≤
      (Fintype.card Pat : ℝ) ^ 2 * mse_ub := by
    calc
      (∑ ω : Ω, ‖∑ π : Pat, err ω π‖ ^ 2) / (Fintype.card Ω : ℝ)
          ≤ (∑ ω : Ω, (Fintype.card Pat : ℝ) * ∑ π : Pat, ‖err ω π‖ ^ 2) / (Fintype.card Ω : ℝ) :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => hcs ω) hΩpos.le
      _ = (Fintype.card Pat : ℝ) *
            ∑ π : Pat, ((∑ ω : Ω, ‖err ω π‖ ^ 2) / (Fintype.card Ω : ℝ)) := by
            rw [← Finset.mul_sum, Finset.sum_comm, mul_div_assoc, Finset.sum_div]
      _ ≤ (Fintype.card Pat : ℝ) * ∑ _π : Pat, mse_ub :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun π _ => hmse π) (Nat.cast_nonneg _)
      _ = (Fintype.card Pat : ℝ) ^ 2 * mse_ub := by
            simp [sq, mul_assoc]
  rw [le_div_iff₀ (sq_pos_of_pos heps)]
  calc
    ((Finset.univ.filter (fun ω : Ω => eps_err ≤ ‖∑ π : Pat, err ω π‖)).card : ℝ) /
        (Fintype.card Ω : ℝ) * eps_err ^ 2
        = (∑ _ω ∈ Finset.univ.filter (fun ω : Ω => eps_err ≤ ‖∑ π : Pat, err ω π‖), eps_err ^ 2) /
          (Fintype.card Ω : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, div_mul_eq_mul_div]
    _ ≤ (∑ ω ∈ Finset.univ.filter (fun ω : Ω => eps_err ≤ ‖∑ π : Pat, err ω π‖),
          ‖∑ π : Pat, err ω π‖ ^ 2) / (Fintype.card Ω : ℝ) := by
            refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω hω => ?_) hΩpos.le
            exact pow_le_pow_left₀ heps.le (Finset.mem_filter.mp hω).2 2
    _ ≤ (∑ ω : Ω, ‖∑ π : Pat, err ω π‖ ^ 2) / (Fintype.card Ω : ℝ) := by
            refine div_le_div_of_nonneg_right ?_ hΩpos.le
            exact Finset.sum_le_univ_sum_of_nonneg fun ω => sq_nonneg _
    _ ≤ (Fintype.card Pat : ℝ) ^ 2 * mse_ub := htot

end PhaseAveraging

/-! ### Part 6: BSGS Discrete-Log Preprocessing Cost Bound (Subset Product) -/

/-- **BSGS Discrete-Log Cost Bound (M3 Vector 4):**
for any prime `P < 2^{1 + floor(eta * n)}` with `eta = 51759 / 100000`, computing discrete logs
of all `n` inputs `a_1, ..., a_n` and target `t` modulo `P` via Baby-Step Giant-Step takes at most
`2 * (n + 1) * (Nat.sqrt P + 1)` group operations, which is strictly bounded by
`4 * (n + 1) * 2^{(2588 / 10000) * n + 1}` (exponentially below `2^{0.48885 * n}`). -/
theorem bsgs_dlog_cost_bound {n P : ℕ}
    (hP : (P : ℝ) ≤ (2 : ℝ) ^ ((51759 / 100000 : ℝ) * (n : ℝ) + 1)) :
    (2 * (n + 1) * (Nat.sqrt P + 1) : ℝ) ≤
    4 * ((n : ℝ) + 1) * (2 : ℝ) ^ ((2588 / 10000 : ℝ) * (n : ℝ) + 1) := by
  have hsq : (Nat.sqrt P : ℝ) ≤ Real.sqrt (P : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
    exact_mod_cast Nat.sqrt_le P
  have hrt : Real.sqrt (P : ℝ) ≤ (2 : ℝ) ^ ((2588 / 10000 : ℝ) * (n : ℝ) + 1) := by
    have hP2 : Real.sqrt (P : ℝ) ≤ Real.sqrt ((2 : ℝ) ^ ((51759 / 100000 : ℝ) * (n : ℝ) + 1)) :=
      Real.sqrt_le_sqrt hP
    refine hP2.trans ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ ((2588 / 10000 : ℝ) * (n : ℝ) + 1) := by
    calc
      (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) := (Real.rpow_zero 2).symm
      _ ≤ (2 : ℝ) ^ ((2588 / 10000 : ℝ) * (n : ℝ) + 1) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by positivity)
  have hsum : (Nat.sqrt P : ℝ) + 1 ≤ 2 * (2 : ℝ) ^ ((2588 / 10000 : ℝ) * (n : ℝ) + 1) := by
    linarith
  have hnn : (0 : ℝ) ≤ 2 * ((n : ℝ) + 1) := by positivity
  calc
    (2 * (n + 1) * (Nat.sqrt P + 1) : ℝ)
        = (2 * ((n : ℝ) + 1)) * ((Nat.sqrt P : ℝ) + 1) := by ring
    _ ≤ (2 * ((n : ℝ) + 1)) * (2 * (2 : ℝ) ^ ((2588 / 10000 : ℝ) * (n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hsum hnn
    _ = 4 * ((n : ℝ) + 1) * (2 : ℝ) ^ ((2588 / 10000 : ℝ) * (n : ℝ) + 1) := by ring

end Papers.subset_sum_product_0488
