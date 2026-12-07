module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Sum
public import Papers.subset_sum_product_0488.Deficiency
public import Papers.subset_sum_product_0488.PrimeCollisions

/-!
# Section 5: Generalized Biased Alias Extraction & Sharpened Lemma 5.2

Formalizes Section 5 of the worst-case Subset Sum & Exact Subset Product engine,
parameterized over an arbitrary shared-block fraction `beta = s0 / m` (instantiating BOTH
`beta = 1/2` for M3 Cert A `0.48956 n` AND `beta = 14/37` for M3 Cert B `0.48885 n`):
1. Flip bijection `I <-> symmDiff I F` for additive weights `(c^F, T^F)` (eq. 5.5) and
   signed subset-sum translation invariance preserving `monoidSupport.card`;
2. Exact-integer discrepancy exclusion (`D != 0`, `P | D`, eqs. 5.9-5.11) AND M3 Vector 4's
   rational-cleared multiplicative discrepancy exclusion (zero factoring of `a_i` or `t`);
3. Exact binomial entropy upper and lower bounds
   `2^{m * h(k/m)} / (m + 1) <= Nat.choose m k <= 2^{m * h(k/m)}` plus balanced split (eq. 5.6);
4. **M3's Sharpened Lemma 5.2** (`|supp(1_{X_1} - 1_{X_2})| <= beta * m` for `X_1, X_2 subseteq S`
   with `|S| <= s0 = beta * m`), dropping the union-bound exponent from `h(mu) + mu` to
   `h(beta * mu) + beta * mu` for BOTH additive Subset Sum and multiplicative Subset Product;
5. `K`-block disjoint packing via `monoidDeficiency_sum_biUnion_le` + Markov deficiency bound +
   Paley-Zygmund / Cauchy-Schwarz modular bucket hitting + `T`-trial exponential amplification +
   cumulative Markov work cap (Theorem 5.1).
-/

public section

namespace Papers.subset_sum_product_0488

open scoped BigOperators

/-! ### Part 1: Flip Bijection & Exact-Integer / Rational-Cleared Exclusion (eqs. 5.5, 5.9-5.11) -/

section FlipAndExclusion

variable {n : ℕ}

/-- Flipped weight vector `c^F_i = -c_i` if `i in F`, else `+c_i` (eq. 5.5). -/
def flipWeight (c : Fin n → ℤ) (F : Finset (Fin n)) (i : Fin n) : ℤ :=
  if i ∈ F then -c i else c i

lemma flipWeight_def (c : Fin n → ℤ) (F : Finset (Fin n)) (i : Fin n) :
    flipWeight c F i = if i ∈ F then -c i else c i := by rfl

/-- Flipped target `T^F = T - sum_{i in F} c_i`. -/
def flipTarget (c : Fin n → ℤ) (F : Finset (Fin n)) (T : ℤ) : ℤ :=
  T - ∑ i ∈ F, c i

lemma flipTarget_def (c : Fin n → ℤ) (F : Finset (Fin n)) (T : ℤ) :
    flipTarget c F T = T - ∑ i ∈ F, c i := by rfl

/-- **Exact Flip Bijection Sum Identity (eq. 5.5):**
`sum_{i in symmDiff I F} c^F_i = (sum_{i in I} c_i) - (sum_{i in F} c_i)`. -/
theorem flip_bijection_sum (c : Fin n → ℤ) (I F : Finset (Fin n)) :
    ∑ i ∈ symmDiff I F, flipWeight c F i = (∑ i ∈ I, c i) - ∑ i ∈ F, c i := by
  classical
  have hsd : symmDiff I F = (I \ F) ∪ (F \ I) := Finset.symmDiff_def I F
  have hdisj : Disjoint (I \ F) (F \ I) :=
    Finset.disjoint_left.mpr fun _ hi1 hi2 =>
      (Finset.mem_sdiff.mp hi1).2 (Finset.mem_sdiff.mp hi2).1
  rw [hsd, Finset.sum_union hdisj]
  have h1 : ∑ i ∈ I \ F, flipWeight c F i = ∑ i ∈ I \ F, c i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hnot : i ∉ F := (Finset.mem_sdiff.mp hi).2
    simp [flipWeight, hnot]
  have h2 : ∑ i ∈ F \ I, flipWeight c F i = -(∑ i ∈ F \ I, c i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hmem : i ∈ F := (Finset.mem_sdiff.mp hi).1
    simp [flipWeight, hmem]
  rw [h1, h2]
  have hI : ∑ i ∈ I, c i = (∑ i ∈ I \ F, c i) + ∑ i ∈ I ∩ F, c i := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter I F), Finset.sdiff_union_inter]
  have hF : ∑ i ∈ F, c i = (∑ i ∈ F \ I, c i) + ∑ i ∈ I ∩ F, c i := by
    rw [← Finset.sum_union (by
      rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter F I),
      Finset.inter_comm, Finset.sdiff_union_inter]
  linarith

/-- Exact target equivalence under `symmDiff · F`. -/
theorem flip_sum_eq_iff (c : Fin n → ℤ) (I F : Finset (Fin n)) (T : ℤ) :
    ∑ i ∈ I, c i = T ↔ ∑ i ∈ symmDiff I F, flipWeight c F i = flipTarget c F T := by
  rw [flip_bijection_sum, flipTarget]
  omega

/-- Exact modular congruence equivalence under `symmDiff · F`. -/
theorem flip_sum_modEq_iff (c : Fin n → ℤ) (I F : Finset (Fin n)) (T P : ℤ) :
    P ∣ ((∑ i ∈ I, c i) - T) ↔
    P ∣ ((∑ i ∈ symmDiff I F, flipWeight c F i) - flipTarget c F T) := by
  rw [flip_bijection_sum, flipTarget]
  have heq : (∑ i ∈ I, c i) - ∑ i ∈ F, c i - (T - ∑ i ∈ F, c i) = (∑ i ∈ I, c i) - T := by ring
  rw [heq]

/-- **Signed Subset-Sum Translation Identity (p. 21):**
for any subset `X subseteq S`,
`sum_{i in X} c^F_i = (sum_{i in symmDiff X (F ∩ S)} c_i) - sum_{i in F ∩ S} c_i`. -/
theorem signed_subset_sum_translate (c : Fin n → ℤ) (F S X : Finset (Fin n)) (hXS : X ⊆ S) :
    ∑ i ∈ X, flipWeight c F i =
    (∑ i ∈ symmDiff X (F ∩ S), c i) - ∑ i ∈ F ∩ S, c i := by
  classical
  have hXeq : X = symmDiff (symmDiff X (F ∩ S)) (F ∩ S) := by simp
  have hsame : ∑ i ∈ X, flipWeight c F i = ∑ i ∈ X, flipWeight c (F ∩ S) i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiS : i ∈ S := hXS hi
    by_cases hiF : i ∈ F <;> simp [flipWeight, hiF, hiS]
  rw [hsame]
  conv_lhs => rw [hXeq]
  exact flip_bijection_sum c (symmDiff X (F ∩ S)) (F ∩ S)

/-- Translation invariance of distinct flipped subset-sum counts on any block `S`. -/
theorem card_flipped_subset_sums_eq (c : Fin n → ℤ) (F S : Finset (Fin n)) :
    (S.powerset.image (fun X => ∑ i ∈ X, flipWeight c F i)).card =
    (monoidSupport (fun i => Multiplicative.ofAdd (c i)) S).card := by
  classical
  set shift : ℤ := ∑ i ∈ F ∩ S, c i
  have h1 : S.powerset.image (fun X => ∑ i ∈ X, flipWeight c F i) =
      (S.powerset.image (fun Y => ∑ i ∈ Y, c i)).image (fun s => s - shift) := by
    ext z
    simp only [Finset.mem_image, Finset.mem_powerset]
    constructor
    · rintro ⟨X, hXS, rfl⟩
      refine ⟨∑ i ∈ symmDiff X (F ∩ S), c i, ⟨symmDiff X (F ∩ S), ?_, rfl⟩, ?_⟩
      · intro i hi
        rcases Finset.mem_symmDiff.mp hi with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact hXS h1
        · exact (Finset.mem_inter.mp h2).2
      · exact (signed_subset_sum_translate c F S X hXS).symm
    · rintro ⟨s, ⟨Y, hYS, rfl⟩, rfl⟩
      refine ⟨symmDiff Y (F ∩ S), ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_symmDiff.mp hi with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact hYS h1
        · exact (Finset.mem_inter.mp h2).2
      · have hsub : symmDiff Y (F ∩ S) ⊆ S := by
          intro i hi
          rcases Finset.mem_symmDiff.mp hi with ⟨h1, _⟩ | ⟨h2, _⟩
          · exact hYS h1
          · exact (Finset.mem_inter.mp h2).2
        rw [signed_subset_sum_translate c F S (symmDiff Y (F ∩ S)) hsub]
        simp [shift]
  rw [h1, Finset.card_image_of_injective _ (fun a b hab => by linarith)]
  -- Match `Multiplicative.ofAdd` image cardinality
  unfold monoidSupport
  have h2 : (S.powerset.image (fun Y => ∏ i ∈ Y, Multiplicative.ofAdd (c i))) =
      (S.powerset.image (fun Y => ∑ i ∈ Y, c i)).image Multiplicative.ofAdd := by
    ext y
    simp only [Finset.mem_image, Finset.mem_powerset]
    constructor
    · rintro ⟨Y, hYS, rfl⟩
      refine ⟨∑ i ∈ Y, c i, ⟨Y, hYS, rfl⟩, ?_⟩
      exact (ofAdd_sum Y c).symm
    · rintro ⟨s, ⟨Y, hYS, rfl⟩, rfl⟩
      exact ⟨Y, hYS, (ofAdd_sum Y c).symm⟩
  rw [h2, Finset.card_image_of_injective _ Multiplicative.ofAdd.injective]

/-- Exact additive pair discrepancy `D(X, Y) = sum_X c^F + sum_Y c^F - T^F` (eq. 5.9).
Completely independent of the modulus `P`. -/
def pairDiscrepancy (c : Fin n → ℤ) (F : Finset (Fin n)) (T : ℤ)
    (X Y : Finset (Fin n)) : ℤ :=
  (∑ i ∈ X, flipWeight c F i) + (∑ i ∈ Y, flipWeight c F i) - flipTarget c F T

lemma pairDiscrepancy_def (c : Fin n → ℤ) (F : Finset (Fin n)) (T : ℤ)
    (X Y : Finset (Fin n)) :
    pairDiscrepancy c F T X Y =
      (∑ i ∈ X, flipWeight c F i) + (∑ i ∈ Y, flipWeight c F i) - flipTarget c F T := by rfl

/-- If `X` and `Y` are disjoint and `pairDiscrepancy = 0`, then `symmDiff (X ∪ Y) F` is an
exact solution to Subset Sum. -/
theorem pairDiscrepancy_eq_zero_of_disjoint (c : Fin n → ℤ) (F : Finset (Fin n)) (T : ℤ)
    {X Y : Finset (Fin n)} (hdisj : Disjoint X Y) :
    pairDiscrepancy c F T X Y = 0 ↔ ∑ i ∈ symmDiff (X ∪ Y) F, c i = T := by
  unfold pairDiscrepancy
  rw [← Finset.sum_union hdisj, sub_eq_zero]
  have hsym : symmDiff (symmDiff (X ∪ Y) F) F = X ∪ Y := by simp
  have h := flip_sum_eq_iff c (symmDiff (X ∪ Y) F) F T
  rw [hsym] at h
  exact h.symm

/-- Bit-length bound on `pairDiscrepancy`: if `|c_i| < 2^b` and `|T| < 2^B_T`, then
`|pairDiscrepancy| < (3 * n + 1) * 2^b + 2^B_T`. -/
lemma pairDiscrepancy_abs_lt (c : Fin n → ℤ) (F X Y : Finset (Fin n)) (T : ℤ)
    {b : ℕ} (hc : ∀ i, |c i| < (2 : ℤ) ^ b) (hT : |T| < (2 : ℤ) ^ b) :
    (pairDiscrepancy c F T X Y).natAbs < (3 * n + 1) * 2 ^ b := by
  have hfw : ∀ i, |flipWeight c F i| ≤ (2 : ℤ) ^ b := fun i => by
    unfold flipWeight
    by_cases hi : i ∈ F
    · simp only [hi, ↓reduceIte, abs_neg]; exact (hc i).le
    · simp only [hi, ↓reduceIte]; exact (hc i).le
  have hsum_le : ∀ S : Finset (Fin n), |∑ i ∈ S, flipWeight c F i| ≤ (n : ℤ) * (2 : ℤ) ^ b := by
    intro S
    calc
      |∑ i ∈ S, flipWeight c F i| ≤ ∑ i ∈ S, |flipWeight c F i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ S, (2 : ℤ) ^ b := Finset.sum_le_sum fun i _ => hfw i
      _ = (S.card : ℤ) * (2 : ℤ) ^ b := by simp
      _ ≤ (n : ℤ) * (2 : ℤ) ^ b := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
  have hF_le : |∑ i ∈ F, c i| ≤ (n : ℤ) * (2 : ℤ) ^ b := by
    calc
      |∑ i ∈ F, c i| ≤ ∑ i ∈ F, |c i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ F, (2 : ℤ) ^ b := Finset.sum_le_sum fun i _ => (hc i).le
      _ = (F.card : ℤ) * (2 : ℤ) ^ b := by simp
      _ ≤ (n : ℤ) * (2 : ℤ) ^ b := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast (Finset.card_le_univ F).trans_eq (Fintype.card_fin n)
  have habs : |pairDiscrepancy c F T X Y| < ((3 * n + 1 : ℕ) : ℤ) * (2 : ℤ) ^ b := by
    unfold pairDiscrepancy flipTarget
    have htri : |(∑ i ∈ X, flipWeight c F i) + (∑ i ∈ Y, flipWeight c F i) - (T - ∑ i ∈ F, c i)| ≤
        |∑ i ∈ X, flipWeight c F i| + |∑ i ∈ Y, flipWeight c F i| + |T| + |∑ i ∈ F, c i| := by
      have heq : (∑ i ∈ X, flipWeight c F i) + (∑ i ∈ Y, flipWeight c F i) - (T - ∑ i ∈ F, c i) =
          ((∑ i ∈ X, flipWeight c F i) + (∑ i ∈ Y, flipWeight c F i)) +
          (-T + ∑ i ∈ F, c i) := by ring
      rw [heq]
      have h1 := abs_add_le
        ((∑ i ∈ X, flipWeight c F i) + (∑ i ∈ Y, flipWeight c F i)) (-T + ∑ i ∈ F, c i)
      have h2 := abs_add_le (∑ i ∈ X, flipWeight c F i) (∑ i ∈ Y, flipWeight c F i)
      have h3 := abs_add_le (-T) (∑ i ∈ F, c i)
      rw [abs_neg] at h3
      linarith
    have h2 : |∑ i ∈ X, flipWeight c F i| + |∑ i ∈ Y, flipWeight c F i| + |T| + |∑ i ∈ F, c i| <
        (n : ℤ) * (2 : ℤ) ^ b + (n : ℤ) * (2 : ℤ) ^ b + (2 : ℤ) ^ b + (n : ℤ) * (2 : ℤ) ^ b := by
      linarith [hsum_le X, hsum_le Y, hF_le, hT]
    have h3 : (n : ℤ) * (2 : ℤ) ^ b + (n : ℤ) * (2 : ℤ) ^ b + (2 : ℤ) ^ b + (n : ℤ) * (2 : ℤ) ^ b =
        ((3 * n + 1 : ℕ) : ℤ) * (2 : ℤ) ^ b := by push_cast; ring
    linarith
  have hcast : ((pairDiscrepancy c F T X Y).natAbs : ℤ) = |pairDiscrepancy c F T X Y| :=
    Int.natCast_natAbs _
  have habs' : ((pairDiscrepancy c F T X Y).natAbs : ℤ) < (((3 * n + 1) * 2 ^ b : ℕ) : ℤ) := by
    rw [hcast]; push_cast; exact habs
  exact Int.ofNat_lt.mp habs'

/-- **Exact-Integer Exclusion Bound (eqs. 5.9-5.11):**
for any pair `(X, Y)` with nonzero exact discrepancy `pairDiscrepancy c F T X Y != 0` and
`|pairDiscrepancy| < 2^B`, the fraction of primes `P in primesInDyadic L` (`L >= 14`) for which
`sum_X c^F + sum_Y c^F = T^F (mod P)` is at most `6 * B * L / 2^L`. -/
theorem additive_pair_exclusion_bound (c : Fin n → ℤ) (F X Y : Finset (Fin n)) (T : ℤ)
    {B L : ℕ} (hL : 14 ≤ L) (hne : pairDiscrepancy c F T X Y ≠ 0)
    (hB : (pairDiscrepancy c F T X Y).natAbs < 2 ^ B) :
    (((primesInDyadic L).filter (fun p : ℕ =>
        (p : ℤ) ∣ pairDiscrepancy c F T X Y)).card : ℝ) /
      ((primesInDyadic L).card : ℝ) ≤
    (6 : ℝ) * (B : ℝ) * (L : ℝ) / (2 : ℝ) ^ L :=
  random_prime_collision_bound hL hne hB

end FlipAndExclusion

/-! ### Part 2: Exact Binomial Entropy Bounds & Balanced Partition (eq. 5.6) -/

section BinomialEntropy

/-- Binary entropy in bits: `h2(p) = Real.binEntropy p / Real.log 2`. -/
noncomputable def binEntropy2 (p : ℝ) : ℝ :=
  Real.binEntropy p / Real.log 2

lemma binEntropy2_def (p : ℝ) : binEntropy2 p = Real.binEntropy p / Real.log 2 := by rfl

/-- Helper: `p^k * (1 - p)^(m - k) = 2^{-(m * binEntropy2 p)}` for `p = k/m`, `0 < k < m`. -/
private lemma binom_prob_eq_two_rpow {m k : ℕ} (hk0 : 0 < k) (hkm : k < m) :
    let p : ℝ := (k : ℝ) / (m : ℝ)
    p ^ k * (1 - p) ^ (m - k) = (2 : ℝ) ^ (-((m : ℝ) * binEntropy2 p)) := by
  intro p
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_trans hk0 hkm)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
  have hmk_pos : (0 : ℝ) < ((m - k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hkm)
  have hp0 : 0 < p := div_pos hk_pos hm_pos
  have h1mp : 1 - p = ((m - k : ℕ) : ℝ) / (m : ℝ) := by
    dsimp only [p]
    rw [Nat.cast_sub hkm.le]
    field_simp [hm_pos.ne']
  have hq0 : 0 < 1 - p := by rw [h1mp]; exact div_pos hmk_pos hm_pos
  have hln2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have harg : Real.log 2 * -((m : ℝ) * binEntropy2 p) =
      Real.log p * (k : ℝ) + Real.log (1 - p) * ((m - k : ℕ) : ℝ) := by
    unfold binEntropy2
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
    dsimp only
    have h1 : (m : ℝ) * p = (k : ℝ) := by dsimp only [p]; field_simp [hm_pos.ne']
    have h2 : (m : ℝ) * (1 - p) = ((m - k : ℕ) : ℝ) := by rw [h1mp]; field_simp [hm_pos.ne']
    field_simp [hln2]
    have h3 : -((m : ℝ) * (-(p * Real.log p) + -((1 - p) * Real.log (1 - p)))) =
        Real.log p * ((m : ℝ) * p) + Real.log (1 - p) * ((m : ℝ) * (1 - p)) := by ring
    rw [h3, h1, h2]
  rw [harg, Real.exp_add, ← Real.rpow_def_of_pos hp0, ← Real.rpow_def_of_pos hq0]
  simp only [Real.rpow_natCast]

/-- **Exact Binomial Upper Bound via Binary Entropy:**
for all `0 <= k <= m` with `0 < m`,
`(Nat.choose m k : ℝ) <= 2^{m * binEntropy2 (k / m)}`. -/
theorem choose_le_two_rpow_binEntropy2 {m k : ℕ} (hm : 0 < m) (hkm : k ≤ m) :
    (Nat.choose m k : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) * binEntropy2 ((k : ℝ) / (m : ℝ))) := by
  by_cases hk0 : k = 0
  · subst hk0
    simp [binEntropy2]
  · by_cases hkm_eq : k = m
    · rw [hkm_eq]
      have hmne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      simp [binEntropy2, div_self hmne]
    · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
      have hkm_lt : k < m := lt_of_le_of_ne hkm hkm_eq
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      set p : ℝ := (k : ℝ) / (m : ℝ)
      have hp0 : 0 ≤ p := by positivity
      have hq0 : 0 ≤ 1 - p := by
        have h1 : p ≤ 1 := (div_le_one hm_pos).mpr (by exact_mod_cast hkm)
        linarith
      have hterm_le : (Nat.choose m k : ℝ) * (p ^ k * (1 - p) ^ (m - k)) ≤ 1 := by
        have hbinom : ∑ j ∈ Finset.range (m + 1),
            p ^ j * (1 - p) ^ (m - j) * (Nat.choose m j : ℝ) = (p + (1 - p)) ^ m :=
          (add_pow p (1 - p) m).symm
        have hmem : k ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hkm)
        have hle := Finset.single_le_sum
          (f := fun j => p ^ j * (1 - p) ^ (m - j) * (Nat.choose m j : ℝ))
          (fun j _ => by positivity) hmem
        rw [hbinom, add_sub_cancel, one_pow] at hle
        linarith
      have hpow_eq := binom_prob_eq_two_rpow hk_pos hkm_lt
      have hpos_pow : 0 < (2 : ℝ) ^ (-((m : ℝ) * binEntropy2 p)) :=
        Real.rpow_pos_of_pos (by norm_num) _
      rw [hpow_eq] at hterm_le
      have hinv : (Nat.choose m k : ℝ) ≤ 1 * ((2 : ℝ) ^ (-((m : ℝ) * binEntropy2 p)))⁻¹ :=
        (le_mul_inv_iff₀ hpos_pow).mpr hterm_le
      rwa [one_mul, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg] at hinv

/-- **Exact Binomial Lower Bound via Binary Entropy:**
for all `0 <= k <= m` with `0 < m`,
`2^{m * binEntropy2 (k / m)} / (m + 1) <= (Nat.choose m k : ℝ)`. -/
theorem two_rpow_binEntropy2_div_le_choose {m k : ℕ} (hm : 0 < m) (hkm : k ≤ m) :
    (2 : ℝ) ^ ((m : ℝ) * binEntropy2 ((k : ℝ) / (m : ℝ))) / ((m : ℝ) + 1) ≤
    (Nat.choose m k : ℝ) := by
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  by_cases hk0 : k = 0
  · subst hk0
    simp only [Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, zero_div, binEntropy2,
      Real.binEntropy_zero, mul_zero, Real.rpow_zero]
    rw [div_le_one hm1_pos]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  · by_cases hkm_eq : k = m
    · rw [hkm_eq]
      have hmne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      simp only [Nat.choose_self, Nat.cast_one, div_self hmne, binEntropy2,
        Real.binEntropy_one, zero_div, mul_zero, Real.rpow_zero]
      rw [div_le_one hm1_pos]
      linarith [Nat.cast_nonneg (α := ℝ) m]
    · have hk_posN : 0 < k := Nat.pos_of_ne_zero hk0
      have hkm_lt : k < m := lt_of_le_of_ne hkm hkm_eq
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_posN
      have hmk_pos : (0 : ℝ) < ((m - k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hkm_lt)
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      set p : ℝ := (k : ℝ) / (m : ℝ)
      have hp0 : 0 < p := div_pos hk_pos hm_pos
      have h1mp : 1 - p = ((m - k : ℕ) : ℝ) / (m : ℝ) := by
        dsimp only [p]
        rw [Nat.cast_sub hkm]
        field_simp [hm_pos.ne']
      have hq0 : 0 < 1 - p := by rw [h1mp]; exact div_pos hmk_pos hm_pos
      set T : ℕ → ℝ := fun j => p ^ j * (1 - p) ^ (m - j) * (Nat.choose m j : ℝ)
      have hstep_up : ∀ j : ℕ, j < k → T j ≤ T (j + 1) := by
        intro j hjk
        have hjm : j < m := lt_of_lt_of_le hjk hkm
        dsimp only [T]
        have hch : (Nat.choose m (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
            (Nat.choose m j : ℝ) * ((m - j : ℕ) : ℝ) := by
          have hN := Nat.choose_succ_right_eq m j
          have hN' : Nat.choose m (j + 1) * (j + 1) = Nat.choose m j * (m - j) := by linarith
          exact_mod_cast hN'
        have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
        have hpow1 : p ^ (j + 1) = p ^ j * p := pow_succ p j
        have hpow2 : (1 - p) ^ (m - j) = (1 - p) ^ (m - (j + 1)) * (1 - p) := by
          have hexp : m - j = (m - (j + 1)) + 1 := by omega
          rw [hexp, pow_succ]
        rw [hpow1, hpow2]
        have hratio : (1 - p) * ((j + 1 : ℕ) : ℝ) ≤ p * ((m - j : ℕ) : ℝ) := by
          rw [h1mp]
          dsimp only [p]
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hm_pos]
          have hle_nat : (m - k) * (j + 1) ≤ k * (m - j) := by
            have hmk_eq : (m - k) + k = m := Nat.sub_add_cancel hkm
            have hmj_eq : (m - j) + j = m := Nat.sub_add_cancel hjm.le
            nlinarith
          exact_mod_cast hle_nat
        have hmul_pos : 0 ≤ p ^ j * (1 - p) ^ (m - (j + 1)) * (Nat.choose m j : ℝ) := by positivity
        have hmul_le := mul_le_mul_of_nonneg_left hratio hmul_pos
        have h1 : p ^ j * ((1 - p) ^ (m - (j + 1)) * (1 - p)) *
            (Nat.choose m j : ℝ) * ((j + 1 : ℕ) : ℝ) ≤
            p ^ j * p * (1 - p) ^ (m - (j + 1)) * ((Nat.choose m j : ℝ) * ((m - j : ℕ) : ℝ)) := by
          linarith
        rw [← hch] at h1
        have h2 : (p ^ j * ((1 - p) ^ (m - (j + 1)) * (1 - p)) * (Nat.choose m j : ℝ)) *
            ((j + 1 : ℕ) : ℝ) ≤
            (p ^ j * p * (1 - p) ^ (m - (j + 1)) * (Nat.choose m (j + 1) : ℝ)) *
            ((j + 1 : ℕ) : ℝ) := by
          linarith
        exact le_of_mul_le_mul_right h2 hj1_pos
      have hstep_dn : ∀ j : ℕ, k ≤ j → j < m → T (j + 1) ≤ T j := by
        intro j hkj hjm
        dsimp only [T]
        have hch : (Nat.choose m (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
            (Nat.choose m j : ℝ) * ((m - j : ℕ) : ℝ) := by
          have hN := Nat.choose_succ_right_eq m j
          have hN' : Nat.choose m (j + 1) * (j + 1) = Nat.choose m j * (m - j) := by linarith
          exact_mod_cast hN'
        have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
        have hpow1 : p ^ (j + 1) = p ^ j * p := pow_succ p j
        have hpow2 : (1 - p) ^ (m - j) = (1 - p) ^ (m - (j + 1)) * (1 - p) := by
          have hexp : m - j = (m - (j + 1)) + 1 := by omega
          rw [hexp, pow_succ]
        rw [hpow1, hpow2]
        have hratio : p * ((m - j : ℕ) : ℝ) ≤ (1 - p) * ((j + 1 : ℕ) : ℝ) := by
          rw [h1mp]
          dsimp only [p]
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hm_pos]
          have hle_nat : k * (m - j) ≤ (m - k) * (j + 1) := by
            have hmk_eq : (m - k) + k = m := Nat.sub_add_cancel hkm
            have hmj_eq : (m - j) + j = m := Nat.sub_add_cancel hjm.le
            nlinarith
          exact_mod_cast hle_nat
        have hmul_pos : 0 ≤ p ^ j * (1 - p) ^ (m - (j + 1)) * (Nat.choose m j : ℝ) := by positivity
        have hmul_le := mul_le_mul_of_nonneg_left hratio hmul_pos
        have h1 : p ^ j * p * (1 - p) ^ (m - (j + 1)) * ((Nat.choose m j : ℝ) * ((m - j : ℕ) : ℝ)) ≤
            p ^ j * ((1 - p) ^ (m - (j + 1)) * (1 - p)) *
            (Nat.choose m j : ℝ) * ((j + 1 : ℕ) : ℝ) := by
          linarith
        rw [← hch] at h1
        have h2 : (p ^ j * p * (1 - p) ^ (m - (j + 1)) * (Nat.choose m (j + 1) : ℝ)) *
            ((j + 1 : ℕ) : ℝ) ≤
            (p ^ j * ((1 - p) ^ (m - (j + 1)) * (1 - p)) * (Nat.choose m j : ℝ)) *
            ((j + 1 : ℕ) : ℝ) := by
          linarith
        exact le_of_mul_le_mul_right h2 hj1_pos
      have hup_le : ∀ b : ℕ, b ≤ k → ∀ a : ℕ, a ≤ b → T a ≤ T b := by
        intro b
        induction b with
        | zero => intro _ a ha; simp [Nat.le_zero.mp ha]
        | succ b ih =>
          intro hbk a hab
          rcases Nat.eq_or_lt_of_le hab with rfl | hlt
          · exact le_rfl
          · exact (ih (by omega) a (by omega)).trans (hstep_up b (by omega))
      have hdn_le : ∀ b : ℕ, k ≤ b → b ≤ m → T b ≤ T k := by
        intro b
        induction b with
        | zero => intro hkb _; simp [Nat.le_zero.mp hkb]
        | succ b ih =>
          intro hkb hbm
          rcases Nat.eq_or_lt_of_le hkb with rfl | hlt
          · exact le_rfl
          · exact (hstep_dn b (by omega) (by omega)).trans (ih (by omega) (by omega))
      have hmax : ∀ j ∈ Finset.range (m + 1), T j ≤ T k := by
        intro j hj
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        by_cases hjk : j ≤ k
        · exact hup_le k le_rfl j hjk
        · exact hdn_le j (by omega) hjm
      have hsum_eq : ∑ j ∈ Finset.range (m + 1), T j = 1 := by
        have hbinom := (add_pow p (1 - p) m).symm
        rw [add_sub_cancel, one_pow] at hbinom
        exact hbinom
      have hsum_le : 1 ≤ ((m : ℝ) + 1) * T k := by
        calc
          (1 : ℝ) = ∑ j ∈ Finset.range (m + 1), T j := hsum_eq.symm
          _ ≤ ∑ _j ∈ Finset.range (m + 1), T k := Finset.sum_le_sum hmax
          _ = ((m : ℝ) + 1) * T k := by simp [Finset.sum_const, nsmul_eq_mul]
      have hpow_eq := binom_prob_eq_two_rpow hk_posN hkm_lt
      dsimp only [T] at hsum_le
      rw [hpow_eq] at hsum_le
      rw [div_le_iff₀ hm1_pos]
      have hmul : (2 : ℝ) ^ ((m : ℝ) * binEntropy2 p) *
          (2 : ℝ) ^ (-((m : ℝ) * binEntropy2 p)) = 1 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero]
      have hpos2 : 0 < (2 : ℝ) ^ ((m : ℝ) * binEntropy2 p) :=
        Real.rpow_pos_of_pos (by norm_num) _
      have hle2 := mul_le_mul_of_nonneg_left hsum_le hpos2.le
      calc
        (2 : ℝ) ^ ((m : ℝ) * binEntropy2 p)
            = (2 : ℝ) ^ ((m : ℝ) * binEntropy2 p) * 1 := (mul_one _).symm
        _ ≤ (2 : ℝ) ^ ((m : ℝ) * binEntropy2 p) *
              (((m : ℝ) + 1) *
                ((2 : ℝ) ^ (-((m : ℝ) * binEntropy2 p)) * (Nat.choose m k : ℝ))) := hle2
        _ = ((2 : ℝ) ^ ((m : ℝ) * binEntropy2 p) * (2 : ℝ) ^ (-((m : ℝ) * binEntropy2 p))) *
              ((Nat.choose m k : ℝ) * ((m : ℝ) + 1)) := by ring
        _ = (Nat.choose m k : ℝ) * ((m : ℝ) + 1) := by rw [hmul, one_mul]

/-- **Balanced Split Product Bound (eq. 5.6, general `beta = s0 / m`):**
for `0 < m`, `0 <= k <= s0 <= m`,
`(choose m k : R) * (choose m (s0 - k) : R) <= 2^{2 * m * binEntropy2 (s0 / (2 * m))}`. -/
theorem choose_split_prod_le {m s0 k : ℕ} (hm : 0 < m) (hks : k ≤ s0) (hsm : s0 ≤ m) :
    (Nat.choose m k : ℝ) * (Nat.choose m (s0 - k) : ℝ) ≤
    (2 : ℝ) ^ (2 * (m : ℝ) * binEntropy2 ((s0 : ℝ) / (2 * (m : ℝ)))) := by
  have h1 := choose_le_two_rpow_binEntropy2 hm (hks.trans hsm)
  have h2 := choose_le_two_rpow_binEntropy2 hm ((Nat.sub_le s0 k).trans hsm)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hconc : binEntropy2 ((k : ℝ) / (m : ℝ)) + binEntropy2 (((s0 - k : ℕ) : ℝ) / (m : ℝ)) ≤
      2 * binEntropy2 ((s0 : ℝ) / (2 * (m : ℝ))) := by
    have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    unfold binEntropy2
    have hmid : (1 / 2 : ℝ) * ((k : ℝ) / (m : ℝ)) +
        (1 / 2 : ℝ) * (((s0 - k : ℕ) : ℝ) / (m : ℝ)) = (s0 : ℝ) / (2 * (m : ℝ)) := by
      rw [Nat.cast_sub hks]
      field_simp [hm_pos.ne']
      ring
    have hk_mem : (k : ℝ) / (m : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hm_pos).mpr (by exact_mod_cast hks.trans hsm)⟩
    have hsk_mem : ((s0 - k : ℕ) : ℝ) / (m : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hm_pos).mpr (by exact_mod_cast (Nat.sub_le s0 k).trans hsm)⟩
    have hcc := Real.strictConcave_binEntropy.concaveOn.2 hk_mem hsk_mem
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hcc
    rw [hmid] at hcc
    rw [← add_div, mul_div_assoc']
    exact div_le_div_of_nonneg_right (by linarith) hln2.le
  calc
    (Nat.choose m k : ℝ) * (Nat.choose m (s0 - k) : ℝ)
        ≤ (2 : ℝ) ^ ((m : ℝ) * binEntropy2 ((k : ℝ) / (m : ℝ))) *
          (2 : ℝ) ^ ((m : ℝ) * binEntropy2 (((s0 - k : ℕ) : ℝ) / (m : ℝ))) :=
          mul_le_mul h1 h2 (Nat.cast_nonneg _) (Real.rpow_nonneg (by norm_num) _)
    _ = (2 : ℝ) ^ ((m : ℝ) * (binEntropy2 ((k : ℝ) / (m : ℝ)) +
          binEntropy2 (((s0 - k : ℕ) : ℝ) / (m : ℝ)))) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← mul_add]
    _ ≤ (2 : ℝ) ^ (2 * (m : ℝ) * binEntropy2 ((s0 : ℝ) / (2 * (m : ℝ)))) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          nlinarith

end BinomialEntropy

/-! ### Part 3: M3's Sharpened Lemma 5.2 (`|supp(1_{X_1} - 1_{X_2})| <= beta * m`) -/

section SharpenedLemma52

/-- Signed ternary vector `v : Fin n -> Int` represented by its disjoint positive and negative
supports `(P, N)` with `|P| + |N| <= s0`. -/
def sparsePairs (n s0 : ℕ) : Finset (Finset (Fin n) × Finset (Fin n)) :=
  (Finset.univ.powerset.filter (fun U : Finset (Fin n) => U.card ≤ s0)).biUnion
    (fun U => U.powerset.image (fun P => (P, U \ P)))

/-- Every difference `(X1 \ X2, X2 \ X1)` of subsets `X1, X2 subseteq S` with `S.card <= s0`
belongs to `sparsePairs n s0`! (M3's exact 1-line fix to Lemma 5.2: support size `<= |S| <= beta*m`,
NOT `m`!) -/
theorem subset_diff_mem_sparsePairs {n s0 : ℕ} {S X1 X2 : Finset (Fin n)}
    (hS : S.card ≤ s0) (h1 : X1 ⊆ S) (h2 : X2 ⊆ S) :
    (X1 \ X2, X2 \ X1) ∈ sparsePairs n s0 := by
  classical
  unfold sparsePairs
  rw [Finset.mem_biUnion]
  refine ⟨symmDiff X1 X2, ?_, ?_⟩
  · rw [Finset.mem_filter]
    refine ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
    have hsub : symmDiff X1 X2 ⊆ S := by
      intro i hi
      rcases Finset.mem_symmDiff.mp hi with ⟨hi1, _⟩ | ⟨hi2, _⟩
      · exact h1 hi1
      · exact h2 hi2
    exact (Finset.card_le_card hsub).trans hS
  · rw [Finset.mem_image]
    refine ⟨X1 \ X2, Finset.mem_powerset.mpr (by
      intro i hi; exact Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp hi))), ?_⟩
    ext i
    · rfl
    · simp only [Finset.mem_sdiff, Finset.mem_symmDiff]
      tauto

/-- **Exact Cardinality Bound for `sparsePairs n s0`:**
`|(sparsePairs n s0)| <= sum_{j=0}^{s0} choose(n, j) * 2^j`. -/
theorem card_sparsePairs_le (n s0 : ℕ) :
    (sparsePairs n s0).card ≤ ∑ j ∈ Finset.range (s0 + 1), Nat.choose n j * 2 ^ j := by
  classical
  unfold sparsePairs
  calc
    ((Finset.univ.powerset.filter (fun U : Finset (Fin n) => U.card ≤ s0)).biUnion
        (fun U => U.powerset.image (fun P => (P, U \ P)))).card
        ≤ ∑ U ∈ Finset.univ.powerset.filter (fun U : Finset (Fin n) => U.card ≤ s0),
            (U.powerset.image (fun P => (P, U \ P))).card := Finset.card_biUnion_le
    _ ≤ ∑ U ∈ Finset.univ.powerset.filter (fun U : Finset (Fin n) => U.card ≤ s0),
            2 ^ U.card := by
          refine Finset.sum_le_sum fun U _ => ?_
          exact Finset.card_image_le.trans_eq (Finset.card_powerset U)
    _ = ∑ j ∈ Finset.range (s0 + 1),
          ∑ U ∈ (Finset.univ.powerset.filter (fun U : Finset (Fin n) => U.card ≤ s0)).filter
            (fun U => U.card = j), 2 ^ U.card := by
          symm
          exact Finset.sum_fiberwise_of_maps_to
            (fun U hU => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hU).2)) _
    _ = ∑ j ∈ Finset.range (s0 + 1), Nat.choose n j * 2 ^ j := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjs : j ≤ s0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hfilt : (Finset.univ.powerset.filter (fun U : Finset (Fin n) => U.card ≤ s0)).filter
              (fun U => U.card = j) = (Finset.univ : Finset (Fin n)).powersetCard j := by
            ext U
            simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
            constructor
            · rintro ⟨⟨hsub, _⟩, hcard⟩; exact ⟨hsub, hcard⟩
            · rintro ⟨hsub, hcard⟩; exact ⟨⟨hsub, hcard.le.trans hjs⟩, hcard⟩
          rw [hfilt]
          have hconst : ∀ U ∈ (Finset.univ : Finset (Fin n)).powersetCard j, 2 ^ U.card = 2 ^ j :=
            fun U hU => by rw [(Finset.mem_powersetCard.mp hU).2]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
            Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Monotonicity of binomial coefficients up to `n / 2`. -/
private lemma choose_mono_le_half {n : ℕ} : ∀ {j k : ℕ}, j ≤ k → 2 * k ≤ n →
    Nat.choose n j ≤ Nat.choose n k := by
  intro j k hjk h2k
  induction k with
  | zero => simp [Nat.le_zero.mp hjk]
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
    · exact le_rfl
    · have h1 := ih (by omega) (by omega)
      have hstep : Nat.choose n k ≤ Nat.choose n (k + 1) := by
        have hch := Nat.choose_succ_right_eq n k
        have hle : k + 1 ≤ n - k := by omega
        have hmul : Nat.choose n k * (k + 1) ≤ Nat.choose n (k + 1) * (k + 1) := by nlinarith
        exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos k)
      exact h1.trans hstep

/-- Entropy cardinality bound for `sparsePairs n s0` when `0 < n` and `2 * s0 <= n`:
`|(sparsePairs n s0)| <= (s0 + 1) * 2^{(binEntropy2(s0 / n) + s0 / n) * n}`. -/
theorem card_sparsePairs_le_two_rpow {n s0 : ℕ} (hn : 0 < n) (h2s : 2 * s0 ≤ n) :
    ((sparsePairs n s0).card : ℝ) ≤
    ((s0 : ℝ) + 1) *
      (2 : ℝ) ^ ((binEntropy2 ((s0 : ℝ) / (n : ℝ)) + (s0 : ℝ) / (n : ℝ)) * (n : ℝ)) := by
  have hsm : s0 ≤ n := by omega
  have h1 : ((sparsePairs n s0).card : ℝ) ≤
      ∑ j ∈ Finset.range (s0 + 1), (Nat.choose n j : ℝ) * (2 : ℝ) ^ j := by
    exact_mod_cast card_sparsePairs_le n s0
  have hmono : ∀ j ∈ Finset.range (s0 + 1),
      (Nat.choose n j : ℝ) * (2 : ℝ) ^ j ≤ (Nat.choose n s0 : ℝ) * (2 : ℝ) ^ s0 := by
    intro j hj
    have hjs : j ≤ s0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hch : Nat.choose n j ≤ Nat.choose n s0 := choose_mono_le_half hjs h2s
    have hpow : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ s0 :=
      pow_le_pow_right₀ (by norm_num) hjs
    exact mul_le_mul (by exact_mod_cast hch) hpow (by positivity) (by positivity)
  have h2 : ∑ j ∈ Finset.range (s0 + 1), (Nat.choose n j : ℝ) * (2 : ℝ) ^ j ≤
      ((s0 : ℝ) + 1) * ((Nat.choose n s0 : ℝ) * (2 : ℝ) ^ s0) := by
    calc
      ∑ j ∈ Finset.range (s0 + 1), (Nat.choose n j : ℝ) * (2 : ℝ) ^ j
          ≤ ∑ _j ∈ Finset.range (s0 + 1), (Nat.choose n s0 : ℝ) * (2 : ℝ) ^ s0 :=
            Finset.sum_le_sum hmono
      _ = ((s0 : ℝ) + 1) * ((Nat.choose n s0 : ℝ) * (2 : ℝ) ^ s0) := by
            simp [Finset.sum_const, nsmul_eq_mul]
  have hch_ent := choose_le_two_rpow_binEntropy2 hn hsm
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hprod : (Nat.choose n s0 : ℝ) * (2 : ℝ) ^ s0 ≤
      (2 : ℝ) ^ ((binEntropy2 ((s0 : ℝ) / (n : ℝ)) + (s0 : ℝ) / (n : ℝ)) * (n : ℝ)) := by
    have hpow2 : (2 : ℝ) ^ s0 = (2 : ℝ) ^ (((s0 : ℝ) / (n : ℝ)) * (n : ℝ)) := by
      rw [div_mul_cancel₀ _ hn_ne, Real.rpow_natCast]
    calc
      (Nat.choose n s0 : ℝ) * (2 : ℝ) ^ s0
          ≤ (2 : ℝ) ^ ((n : ℝ) * binEntropy2 ((s0 : ℝ) / (n : ℝ))) *
            (2 : ℝ) ^ (((s0 : ℝ) / (n : ℝ)) * (n : ℝ)) := by
              rw [← hpow2]
              exact mul_le_mul_of_nonneg_right hch_ent (by positivity)
      _ = (2 : ℝ) ^ ((binEntropy2 ((s0 : ℝ) / (n : ℝ)) + (s0 : ℝ) / (n : ℝ)) * (n : ℝ)) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 1; ring
  exact (h1.trans h2).trans (mul_le_mul_of_nonneg_left hprod (by positivity))

/-- **M3's Sharpened Lemma 5.2 (Unified for Additive & Multiplicative Discrepancy Functions):**
given ANY discrepancy function `disc : Finset (Fin n) x Finset (Fin n) -> Int` whose nonzero values
on `sparsePairs n s0` have `natAbs < 2^B`, the fraction of primes in `primesInDyadic L` (`L >= 14`)
dividing ANY nonzero `disc (P_pos, P_neg)` over `(P_pos, P_neg) in sparsePairs n s0` is at most
`(s0 + 1) * 2^{(binEntropy2(s0 / n) + s0 / n) * n} * (6 * B * L / 2^L)`. -/
theorem sharpened_lemma_5_2 {n s0 B L : ℕ} (hn : 0 < n) (h2s : 2 * s0 ≤ n) (hL : 14 ≤ L)
    (disc : Finset (Fin n) × Finset (Fin n) → ℤ)
    (hB : ∀ v ∈ sparsePairs n s0, disc v ≠ 0 → (disc v).natAbs < 2 ^ B) :
    (((primesInDyadic L).filter (fun p : ℕ =>
        ∃ v ∈ sparsePairs n s0, disc v ≠ 0 ∧ (p : ℤ) ∣ disc v)).card : ℝ) /
      ((primesInDyadic L).card : ℝ) ≤
    ((s0 : ℝ) + 1) * (2 : ℝ) ^ ((binEntropy2 ((s0 : ℝ) / (n : ℝ)) + (s0 : ℝ) / (n : ℝ)) * (n : ℝ)) *
      ((6 : ℝ) * (B : ℝ) * (L : ℝ) / (2 : ℝ) ^ L) := by
  classical
  have hsub : (primesInDyadic L).filter (fun p : ℕ =>
      ∃ v ∈ sparsePairs n s0, disc v ≠ 0 ∧ (p : ℤ) ∣ disc v) ⊆
      (sparsePairs n s0).biUnion (fun v =>
        if disc v ≠ 0 then (primesInDyadic L).filter (fun p : ℕ => (p : ℤ) ∣ disc v) else ∅) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpL, v, hv, hne, hdvd⟩
    rw [Finset.mem_biUnion]
    exact ⟨v, hv, by simp [hne, hpL, hdvd]⟩
  have hPpos : (0 : ℝ) < ((primesInDyadic L).card : ℝ) := by
    have hge := primesInDyadic_card_ge hL
    have hpos : (0 : ℝ) < (2 : ℝ) ^ L / (6 * (L : ℝ)) := by positivity
    linarith
  have hcard :
      (((primesInDyadic L).filter (fun p : ℕ =>
        ∃ v ∈ sparsePairs n s0, disc v ≠ 0 ∧ (p : ℤ) ∣ disc v)).card : ℝ) /
        ((primesInDyadic L).card : ℝ) ≤
      ∑ v ∈ sparsePairs n s0,
        (((if disc v ≠ 0 then
            (primesInDyadic L).filter (fun p : ℕ => (p : ℤ) ∣ disc v) else ∅).card : ℝ) /
          ((primesInDyadic L).card : ℝ)) := by
    rw [← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ hPpos.le
    have hN : ((primesInDyadic L).filter (fun p : ℕ =>
        ∃ v ∈ sparsePairs n s0, disc v ≠ 0 ∧ (p : ℤ) ∣ disc v)).card ≤
        ∑ v ∈ sparsePairs n s0,
          (if disc v ≠ 0 then
            (primesInDyadic L).filter (fun p : ℕ => (p : ℤ) ∣ disc v) else ∅).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    exact_mod_cast hN
  have hterm : ∀ v ∈ sparsePairs n s0,
      ((if disc v ≠ 0 then
        (primesInDyadic L).filter (fun p : ℕ => (p : ℤ) ∣ disc v) else ∅).card : ℝ) /
        ((primesInDyadic L).card : ℝ) ≤
      (6 : ℝ) * (B : ℝ) * (L : ℝ) / (2 : ℝ) ^ L := by
    intro v hv
    split_ifs with hne
    · exact random_prime_collision_bound hL hne (hB v hv hne)
    · simp only [Finset.card_empty, Nat.cast_zero, zero_div]
      positivity
  calc
    (((primesInDyadic L).filter (fun p : ℕ =>
        ∃ v ∈ sparsePairs n s0, disc v ≠ 0 ∧ (p : ℤ) ∣ disc v)).card : ℝ) /
        ((primesInDyadic L).card : ℝ)
        ≤ ∑ _v ∈ sparsePairs n s0, ((6 : ℝ) * (B : ℝ) * (L : ℝ) / (2 : ℝ) ^ L) :=
          hcard.trans (Finset.sum_le_sum hterm)
    _ = ((sparsePairs n s0).card : ℝ) * ((6 : ℝ) * (B : ℝ) * (L : ℝ) / (2 : ℝ) ^ L) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((s0 : ℝ) + 1) *
          (2 : ℝ) ^ ((binEntropy2 ((s0 : ℝ) / (n : ℝ)) + (s0 : ℝ) / (n : ℝ)) * (n : ℝ)) *
          ((6 : ℝ) * (B : ℝ) * (L : ℝ) / (2 : ℝ) ^ L) :=
          mul_le_mul_of_nonneg_right (card_sparsePairs_le_two_rpow hn h2s) (by positivity)

/-- Concrete additive discrepancy on `sparsePairs`: `sum_{i in P} c_i - sum_{i in N} c_i`. -/
def additiveSparseDisc {n : ℕ} (c : Fin n → ℤ) (v : Finset (Fin n) × Finset (Fin n)) : ℤ :=
  (∑ i ∈ v.1, c i) - ∑ i ∈ v.2, c i

lemma additiveSparseDisc_def {n : ℕ} (c : Fin n → ℤ) (v : Finset (Fin n) × Finset (Fin n)) :
    additiveSparseDisc c v = (∑ i ∈ v.1, c i) - ∑ i ∈ v.2, c i := by rfl

/-- Multiplicative discrepancy on `sparsePairs`: `prod_{i in P} a_i - prod_{i in N} a_i`. -/
def multSparseDisc {n : ℕ} (a : Fin n → ℕ) (v : Finset (Fin n) × Finset (Fin n)) : ℤ :=
  ((∏ i ∈ v.1, a i : ℕ) : ℤ) - ((∏ i ∈ v.2, a i : ℕ) : ℤ)

lemma multSparseDisc_def {n : ℕ} (a : Fin n → ℕ) (v : Finset (Fin n) × Finset (Fin n)) :
    multSparseDisc a v = ((∏ i ∈ v.1, a i : ℕ) : ℤ) - ((∏ i ∈ v.2, a i : ℕ) : ℤ) := by rfl

/-- If two subsets `X1, X2 subseteq S` have distinct subset products `prod_{X1} a != prod_{X2} a`,
then `multSparseDisc a (X1 \ X2, X2 \ X1) != 0` and any prime `P` not dividing any `a_i` with
`prod_{X1} a ≡ prod_{X2} a [MOD P]` divides `multSparseDisc a (X1 \ X2, X2 \ X1)`. -/
lemma multSparseDisc_dvd_of_prod_modEq {n : ℕ} (a : Fin n → ℕ) {p : ℕ} (hp : p.Prime)
    (hndvd : ∀ i : Fin n, ¬ p ∣ a i) {X1 X2 : Finset (Fin n)}
    (hmod : (∏ i ∈ X1, a i) ≡ (∏ i ∈ X2, a i) [MOD p]) :
    (p : ℤ) ∣ multSparseDisc a (X1 \ X2, X2 \ X1) := by
  classical
  have h1 : ∏ i ∈ X1, a i = (∏ i ∈ X1 \ X2, a i) * ∏ i ∈ X1 ∩ X2, a i := by
    rw [← Finset.prod_union (Finset.disjoint_sdiff_inter X1 X2), Finset.sdiff_union_inter]
  have h2 : ∏ i ∈ X2, a i = (∏ i ∈ X2 \ X1, a i) * ∏ i ∈ X1 ∩ X2, a i := by
    rw [← Finset.prod_union (by rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter X2 X1),
      Finset.inter_comm, Finset.sdiff_union_inter]
  have hdvd_all : (p : ℤ) ∣ (((∏ i ∈ X1, a i : ℕ) : ℤ) - ((∏ i ∈ X2, a i : ℕ) : ℤ)) := by
    exact (Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hmod.symm))
  have hfac : (((∏ i ∈ X1, a i : ℕ) : ℤ) - ((∏ i ∈ X2, a i : ℕ) : ℤ)) =
      multSparseDisc a (X1 \ X2, X2 \ X1) * ((∏ i ∈ X1 ∩ X2, a i : ℕ) : ℤ) := by
    unfold multSparseDisc
    rw [h1, h2]
    push_cast
    ring
  rw [hfac] at hdvd_all
  have hcop : ¬ p ∣ ∏ i ∈ X1 ∩ X2, a i := by
    have haux : ∀ s : Finset (Fin n), ¬ p ∣ ∏ i ∈ s, a i := by
      intro s
      refine Finset.induction_on s ?_ ?_
      · simp [hp.not_dvd_one]
      · intro i t hit ih hd
        rw [Finset.prod_insert hit] at hd
        rcases hp.dvd_mul.mp hd with h1 | h2
        · exact hndvd i h1
        · exact ih h2
    exact haux (X1 ∩ X2)
  have hdvd_nat : p ∣ (multSparseDisc a (X1 \ X2, X2 \ X1)).natAbs * (∏ i ∈ X1 ∩ X2, a i) := by
    have h1 := Int.ofNat_dvd_left.mp hdvd_all
    rwa [Int.natAbs_mul, Int.natAbs_natCast] at h1
  have hdvd_left : p ∣ (multSparseDisc a (X1 \ X2, X2 \ X1)).natAbs :=
    (hp.dvd_mul.mp hdvd_nat).resolve_right hcop
  exact Int.ofNat_dvd_left.mpr hdvd_left

end SharpenedLemma52

/-! ### Part 4: K-Block Packing, Paley-Zygmund Hitting & T-Trial Theorem 5.1 -/

section RecoveryAndWork

variable {M : Type*} [CommMonoid M] [DecidableEq M]

/-- **K-Block Disjoint Packing + Markov Deficiency Bound (Section 5.3):**
given `K` pairwise disjoint subsets `S : Fin K -> Finset (Fin n)` inside `V` with total deficiency
`monoidDeficiency a V <= D_max`, for `theta_max > 0`, the fraction of blocks `j : Fin K`
with `monoidDeficiency a (S j) <= theta_max` is at least `1 - D_max / (K * theta_max)`. -/
theorem k_block_deficiency_markov {n K : ℕ} (hK : 0 < K)
    (a : Fin n → M) (V : Finset (Fin n)) (S : Fin K → Finset (Fin n))
    (hsub : ∀ j : Fin K, S j ⊆ V)
    (hdisj : ((Finset.univ : Finset (Fin K)) : Set (Fin K)).PairwiseDisjoint S)
    {D_max theta_max : ℝ} (hth : 0 < theta_max)
    (hD : monoidDeficiency a V ≤ D_max) :
    1 - D_max / ((K : ℝ) * theta_max) ≤
    (((Finset.univ : Finset (Fin K)).filter
      (fun j => monoidDeficiency a (S j) ≤ theta_max)).card : ℝ) / (K : ℝ) := by
  classical
  have hsum_le : ∑ j : Fin K, monoidDeficiency a (S j) ≤ D_max := by
    have h1 := monoidDeficiency_sum_biUnion_le a (Finset.univ : Finset (Fin K)) S hdisj
    have h2 : Finset.univ.biUnion S ⊆ V := Finset.biUnion_subset.mpr fun j _ => hsub j
    exact (h1.trans (monoidDeficiency_mono a h2)).trans hD
  set good := (Finset.univ : Finset (Fin K)).filter (fun j => monoidDeficiency a (S j) ≤ theta_max)
  set bad := (Finset.univ : Finset (Fin K)).filter (fun j => ¬ monoidDeficiency a (S j) ≤ theta_max)
  have hbad_le : (bad.card : ℝ) * theta_max ≤ D_max := by
    calc
      (bad.card : ℝ) * theta_max = ∑ _j ∈ bad, theta_max := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ bad, monoidDeficiency a (S j) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hlt : theta_max < monoidDeficiency a (S j) :=
              lt_of_not_ge (Finset.mem_filter.mp hj).2
            exact hlt.le
      _ ≤ ∑ j : Fin K, monoidDeficiency a (S j) :=
            Finset.sum_le_univ_sum_of_nonneg fun j => monoidDeficiency_nonneg a (S j)
      _ ≤ D_max := hsum_le
  have htot : good.card + bad.card = K := by
    simpa [good, bad, Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin K)))
        (p := fun j => monoidDeficiency a (S j) ≤ theta_max)
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hbad_div : (bad.card : ℝ) / (K : ℝ) ≤ D_max / ((K : ℝ) * theta_max) := by
    rw [div_le_div_iff₀ hKpos (mul_pos hKpos hth)]
    nlinarith
  have hgood_eq : (good.card : ℝ) / (K : ℝ) = 1 - (bad.card : ℝ) / (K : ℝ) := by
    have htotR : (good.card : ℝ) + (bad.card : ℝ) = (K : ℝ) := by exact_mod_cast htot
    field_simp [hKpos.ne']
    linarith
  linarith

/-- **Paley-Zygmund / Cauchy-Schwarz Bucket Coverage Bound (Section 5.3, p. 22):**
for any finite set of buckets `Bkt` and nonnegative multiplicities `z : Bkt -> R`,
`(sum_{r in Bkt} z r)^2 <= (#{r in Bkt | 0 < z r}) * (sum_{r in Bkt} (z r)^2)`. -/
theorem paley_zygmund_bucket_coverage {Bkt : Type*} [Fintype Bkt]
    (z : Bkt → ℝ) (hz : ∀ r, 0 ≤ z r) :
    (∑ r : Bkt, z r) ^ 2 ≤
    (((Finset.univ : Finset Bkt).filter (fun r => 0 < z r)).card : ℝ) *
      ∑ r : Bkt, (z r) ^ 2 := by
  classical
  set posB := (Finset.univ : Finset Bkt).filter (fun r => 0 < z r)
  have hsum_eq : ∑ r : Bkt, z r = ∑ r ∈ posB, (1 : ℝ) * z r := by
    simp only [one_mul]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun r _ hr => ?_
    have hle : z r ≤ 0 := le_of_not_gt (by simpa [posB] using hr)
    exact le_antisymm hle (hz r)
  rw [hsum_eq]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq posB (fun _ => (1 : ℝ)) z
  have hones : ∑ _r ∈ posB, (1 : ℝ) ^ 2 = (posB.card : ℝ) := by simp
  rw [hones] at hcs
  refine hcs.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  exact Finset.sum_le_univ_sum_of_nonneg fun r => sq_nonneg (z r)

/-- **Independent `T`-Trial Exponential Failure Bound:**
if a single trial succeeds with probability `p >= p0` (`p <= 1`), then `T` independent
trials all fail with probability `(1 - p)^T <= exp(-p0 * T)`. -/
theorem independent_trials_failure_le {p p0 : ℝ} (hp : p0 ≤ p) (hp1 : p ≤ 1) (T : ℕ) :
    (1 - p) ^ T ≤ Real.exp (-p0 * (T : ℝ)) := by
  have h1 : 0 ≤ 1 - p := by linarith
  have h2 : 1 - p ≤ Real.exp (-p0) := by
    have := Real.add_one_le_exp (-p0)
    linarith
  calc
    (1 - p) ^ T ≤ (Real.exp (-p0)) ^ T := pow_le_pow_left₀ h1 h2 T
    _ = Real.exp (-p0 * (T : ℝ)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring

/-- **Cumulative Markov Work Cap Bound Across `T` Trials (Theorem 5.1):**
if `T` trials over a finite probability space `Omega` satisfy `E[work_t] <= mu_trial` for every
`t : Fin T`, then the probability that cumulative work `sum_t work_t` reaches `C_cap > 0` is at most
`(T * mu_trial) / C_cap`. -/
theorem cumulative_work_markov_cap {Ω : Type*} [Fintype Ω]
    (hΩ : 0 < Fintype.card Ω) (T : ℕ)
    (work : Fin T → Ω → ℝ) (hnn : ∀ t ω, 0 ≤ work t ω)
    {mu_trial C_cap : ℝ} (hC : 0 < C_cap)
    (hmean : ∀ t : Fin T, (∑ ω : Ω, work t ω) / (Fintype.card Ω : ℝ) ≤ mu_trial) :
    ((Finset.univ.filter (fun ω : Ω => C_cap ≤ ∑ t : Fin T, work t ω)).card : ℝ) /
      (Fintype.card Ω : ℝ) ≤
    ((T : ℝ) * mu_trial) / C_cap := by
  classical
  have hΩpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr hΩ
  rw [le_div_iff₀ hC]
  calc
    ((Finset.univ.filter (fun ω : Ω => C_cap ≤ ∑ t : Fin T, work t ω)).card : ℝ) /
        (Fintype.card Ω : ℝ) * C_cap
        = (∑ _ω ∈ Finset.univ.filter (fun ω : Ω => C_cap ≤ ∑ t : Fin T, work t ω), C_cap) /
            (Fintype.card Ω : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, div_mul_eq_mul_div]
    _ ≤ (∑ ω ∈ Finset.univ.filter (fun ω : Ω => C_cap ≤ ∑ t : Fin T, work t ω),
          ∑ t : Fin T, work t ω) / (Fintype.card Ω : ℝ) := by
            refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω hω => ?_) hΩpos.le
            exact (Finset.mem_filter.mp hω).2
    _ ≤ (∑ ω : Ω, ∑ t : Fin T, work t ω) / (Fintype.card Ω : ℝ) := by
            refine div_le_div_of_nonneg_right ?_ hΩpos.le
            exact Finset.sum_le_univ_sum_of_nonneg fun ω =>
              Finset.sum_nonneg fun t _ => hnn t ω
    _ = ∑ t : Fin T, ((∑ ω : Ω, work t ω) / (Fintype.card Ω : ℝ)) := by
            rw [Finset.sum_comm, Finset.sum_div]
    _ ≤ ∑ _t : Fin T, mu_trial := Finset.sum_le_sum fun t _ => hmean t
    _ = (T : ℝ) * mu_trial := by simp [Finset.sum_const, nsmul_eq_mul]

end RecoveryAndWork

end Papers.subset_sum_product_0488
