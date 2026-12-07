module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Factors
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random-Prime Collision Bounds and Rational-Cleared Multiplicative Discrepancy

This module proves:
1. Elementary prime-divisor bit bound: any nonzero `D : Int` with `|D| < 2^B` has fewer than `B`
   distinct prime factors (`card_primeFactors_lt_bits`).
2. Self-contained elementary prime-interval lower bound (`primesInDyadic_card_ge`) with ZERO
   Prime Number Theorem dependency: for all `L >= 14`,
   `#{p in [2^L, 2^(L+1)) | p.Prime} >= 2^L / (6 * L)`,
   proved directly from the central binomial prime factorization (`Nat.centralBinom`).
3. Random-prime collision bound (OpenAI `[138]` Lemma 2.5, `random_prime_collision_bound`):
   `Pr_{p in primesInDyadic L}[p | D] <= 6 * B * L / 2^L`.
4. Rational-cleared multiplicative collision theorem (M3 Vector 4, ZERO factoring of `a_i` or `t`):
   for flipped Subset Product multiplicity vectors `mu_i in {0, 1, 2}`, reduced discrete-log
   equality mod `(P - 1)` forces `P | multDiscrepancy a t F mu`, where `multDiscrepancy` is a
   `P`-independent exact integer of at most `(2 * n + 1) * b` bits!
-/

public section

namespace Papers.subset_sum_product_0488

open scoped BigOperators

/-! ### Part 1: Prime-Factor Bit Bound -/

/-- A positive natural number `< 2^B` has fewer than `B` distinct prime factors. -/
theorem card_primeFactors_lt_of_lt_two_pow {m B : ℕ} (hm : m ≠ 0) (hB : m < 2 ^ B) :
    m.primeFactors.card < B := by
  have hpow : 2 ^ m.primeFactors.card ≤ ∏ p ∈ m.primeFactors, p := by
    calc
      2 ^ m.primeFactors.card = ∏ _p ∈ m.primeFactors, (2 : ℕ) := by simp
      _ ≤ ∏ p ∈ m.primeFactors, p :=
            Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have hprod : ∏ p ∈ m.primeFactors, p ≤ m :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.prod_primeFactors_dvd m)
  have hlt : 2 ^ m.primeFactors.card < 2 ^ B := lt_of_le_of_lt (hpow.trans hprod) hB
  exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt

/-- Any nonzero integer `D` with `D.natAbs < 2^B` has fewer than `B` distinct prime divisors. -/
theorem card_primeFactors_lt_bits {D : ℤ} {B : ℕ} (hD : D ≠ 0) (hB : D.natAbs < 2 ^ B) :
    D.natAbs.primeFactors.card < B :=
  card_primeFactors_lt_of_lt_two_pow (Int.natAbs_ne_zero.mpr hD) hB

/-! ### Part 2: Elementary Prime-Interval Lower Bound (Zero PNT Dependency) -/

/-- The set of primes in the dyadic interval `[2^L, 2^(L+1))`. -/
def primesInDyadic (L : ℕ) : Finset ℕ :=
  (Finset.Ico (2 ^ L) (2 ^ (L + 1))).filter Nat.Prime

/-- Factorization upper bound for `Nat.centralBinom n` retaining the primes in `(n, 2*n]`. -/
lemma centralBinom_le_mul_primes_Ioc {n : ℕ} (hn : 2 < n) :
    Nat.centralBinom n ≤
      (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) *
        (2 * n) ^ ((Finset.Ioc n (2 * n)).filter Nat.Prime).card := by
  have n_pos : 0 < n := by omega
  have n2_pos : 1 ≤ 2 * n := by omega
  let f : ℕ → ℕ := fun p => p ^ (Nat.centralBinom n).factorization p
  have hfact : Nat.centralBinom n = ∏ p ∈ Finset.range (2 * n + 1), f p :=
    (Nat.prod_pow_factorization_centralBinom n).symm
  rw [hfact]
  -- Split `range (2*n+1)` into `p <= 2*n/3` and `p > 2*n/3`.
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range (2 * n + 1)) (· ≤ 2 * n / 3)]
  refine Nat.mul_le_mul ?_ ?_
  · -- Part A: primes `p <= 2*n/3` (standard Erdős bound).
    let S := (Finset.range (2 * n / 3 + 1)).filter Nat.Prime
    have hA_eq : ∏ p ∈ (Finset.range (2 * n + 1)).filter (· ≤ 2 * n / 3), f p = ∏ p ∈ S, f p := by
      have hset : (Finset.range (2 * n + 1)).filter (· ≤ 2 * n / 3) =
          Finset.range (2 * n / 3 + 1) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [hset]
      refine (Finset.prod_filter_of_ne fun p _ h => ?_).symm
      contrapose h
      dsimp only [f]
      rw [Nat.factorization_eq_zero_of_not_prime (Nat.centralBinom n) h, pow_zero]
    rw [hA_eq, ← Finset.prod_filter_mul_prod_filter_not S (· ≤ Nat.sqrt (2 * n))]
    refine Nat.mul_le_mul ?_ ?_
    · refine (Finset.prod_le_prod fun p _ =>
          Nat.pow_factorization_choose_le (mul_pos two_pos n_pos)).trans ?_
      rw [Finset.prod_const]
      refine Nat.pow_le_pow_right n2_pos ?_
      have hcardIcc : (Finset.Icc 1 (Nat.sqrt (2 * n))).card = Nat.sqrt (2 * n) := by
        rw [Nat.card_Icc, Nat.add_sub_cancel]
      refine (Finset.card_le_card fun p hp => ?_).trans hcardIcc.le
      obtain ⟨hpS, hpsq⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hpS).2.one_lt.le, hpsq⟩
    · refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
      refine (Finset.prod_le_prod fun p hp => (?_ : f p ≤ p)).trans ?_
      · obtain ⟨hpS, hgt⟩ := Finset.mem_filter.mp hp
        have hpr := (Finset.mem_filter.mp hpS).2
        refine (Nat.pow_le_pow_right hpr.one_lt.le ?_).trans (pow_one p).le
        exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (not_le.mp hgt))
      · refine Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _) ?_
        exact fun p hp _ => (Finset.mem_filter.mp hp).2.one_lt.le
  · -- Part B: `2*n/3 < p <= 2*n`: only primes in `(n, 2*n]` have nonzero factorization (<= 1).
    let T := (Finset.Ioc n (2 * n)).filter Nat.Prime
    have hB_eq : ∏ p ∈ (Finset.range (2 * n + 1)).filter (fun p => ¬ p ≤ 2 * n / 3), f p =
        ∏ p ∈ T, f p := by
      have hsub : T ⊆ (Finset.range (2 * n + 1)).filter (fun p => ¬ p ≤ 2 * n / 3) := by
        intro p hp
        obtain ⟨hpI, _⟩ := Finset.mem_filter.mp hp
        obtain ⟨hgt, hle⟩ := Finset.mem_Ioc.mp hpI
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
      refine (Finset.prod_subset hsub fun p hp hpT => ?_).symm
      obtain ⟨hpR, hgt⟩ := Finset.mem_filter.mp hp
      rw [Finset.mem_range] at hpR
      dsimp only [f]
      by_cases hpr : p.Prime
      · have hle : p ≤ n := by
          by_contra hgt_n
          push Not at hgt_n
          exact hpT (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hgt_n, by omega⟩, hpr⟩)
        have h3 : 2 * n < 3 * p := by omega
        rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn hle h3, pow_zero]
      · rw [Nat.factorization_eq_zero_of_not_prime (Nat.centralBinom n) hpr, pow_zero]
    rw [hB_eq]
    calc
      ∏ p ∈ T, f p ≤ ∏ _p ∈ T, (2 * n) := by
        refine Finset.prod_le_prod fun p hp => ?_
        obtain ⟨hpI, hpr⟩ := Finset.mem_filter.mp hp
        obtain ⟨hgt, hle⟩ := Finset.mem_Ioc.mp hpI
        have hsq : 2 * n < p ^ 2 := by nlinarith
        have hfac1 : (Nat.centralBinom n).factorization p ≤ 1 :=
          Nat.factorization_choose_le_one hsq
        exact ((Nat.pow_le_pow_right hpr.one_lt.le hfac1).trans (pow_one p).le).trans hle
      _ = (2 * n) ^ T.card := by simp

/-- Elementary arithmetic induction: for all `L >= 14`,
`3 * (L + (L + 1) * 2^(L / 2 + 1)) <= 2^L`. -/
lemma three_mul_dyadic_overhead_le {L : ℕ} (hL : 14 ≤ L) :
    3 * (L + (L + 1) * 2 ^ (L / 2 + 1)) ≤ 2 ^ L := by
  induction L using Nat.strongRecOn with
  | ind L ih =>
    by_cases h14 : L = 14
    · subst h14; norm_num
    · by_cases h15 : L = 15
      · subst h15; norm_num
      · have hge16 : 16 ≤ L := by omega
        have hprev := ih (L - 2) (by omega) (by omega)
        have hhalf : L / 2 + 1 = ((L - 2) / 2 + 1) + 1 := by omega
        have hpow_half : 2 ^ (L / 2 + 1) = 2 * 2 ^ ((L - 2) / 2 + 1) := by
          rw [hhalf, pow_succ']
        have hpow_full : 2 ^ L = 4 * 2 ^ (L - 2) := by
          have : L = (L - 2) + 2 := by omega
          conv_lhs => rw [this]
          ring
        rw [hpow_half, hpow_full]
        have hstep : 3 * (L + (L + 1) * (2 * 2 ^ ((L - 2) / 2 + 1))) ≤
            4 * (3 * (L - 2 + (L - 2 + 1) * 2 ^ ((L - 2) / 2 + 1))) := by
          set k := L - 2
          set q := 2 ^ (k / 2 + 1)
          have hk : 14 ≤ k := by omega
          have h1 : 1 ≤ q := Nat.one_le_pow _ _ (by norm_num)
          have hL2 : L = k + 2 := by omega
          rw [hL2]
          nlinarith
        exact hstep.trans (Nat.mul_le_mul_left 4 hprev)

/-- For `L >= 2`, primes in `[2^L, 2^(L+1))` coincide with primes in `(2^L, 2 * 2^L]`. -/
lemma primesInDyadic_eq_Ioc {L : ℕ} (hL : 2 ≤ L) :
    primesInDyadic L = (Finset.Ioc (2 ^ L) (2 * 2 ^ L)).filter Nat.Prime := by
  ext p
  simp only [primesInDyadic, Finset.mem_filter, Finset.mem_Ico, Finset.mem_Ioc]
  have h2pow : 2 ^ (L + 1) = 2 * 2 ^ L := by ring
  rw [h2pow]
  have hnot1 : ¬ (2 ^ L).Prime := by
    intro hp
    have hdvd : 2 ∣ 2 ^ L := dvd_pow_self 2 (by omega)
    rcases hp.eq_one_or_self_of_dvd 2 hdvd with h | h
    · omega
    · have : 4 ≤ 2 ^ L := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hL
      omega
  have hnot2 : ¬ (2 * 2 ^ L).Prime := by
    intro hp
    have hdvd : 2 ∣ 2 * 2 ^ L := dvd_mul_right 2 (2 ^ L)
    rcases hp.eq_one_or_self_of_dvd 2 hdvd with h | h
    · omega
    · have : 4 ≤ 2 ^ L := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hL
      omega
  constructor
  · rintro ⟨⟨hle, hlt⟩, hpr⟩
    refine ⟨⟨?_, le_of_lt hlt⟩, hpr⟩
    rcases eq_or_lt_of_le hle with rfl | hgt
    · exact absurd hpr hnot1
    · exact hgt
  · rintro ⟨⟨hgt, hle⟩, hpr⟩
    refine ⟨⟨le_of_lt hgt, ?_⟩, hpr⟩
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact absurd hpr hnot2
    · exact hlt

/-- Elementary prime-interval counting lower bound (NO Prime Number Theorem needed):
for all `L >= 14`, `2^L <= 6 * L * (primesInDyadic L).card`. -/
theorem two_pow_le_six_mul_card_primesInDyadic {L : ℕ} (hL : 14 ≤ L) :
    2 ^ L ≤ 6 * L * (primesInDyadic L).card := by
  set n := 2 ^ L
  have hn_ge4 : 4 ≤ n := by
    have : 2 ^ 2 ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
    dsimp [n]; omega
  have hn_gt2 : 2 < n := by omega
  have hfour : 4 ^ n < n * Nat.centralBinom n := Nat.four_pow_lt_mul_centralBinom n hn_ge4
  have hcb := centralBinom_le_mul_primes_Ioc hn_gt2
  rw [← primesInDyadic_eq_Ioc (by omega : 2 ≤ L)] at hcb
  set P := (primesInDyadic L).card
  have hsq : Nat.sqrt (2 * n) ≤ 2 ^ (L / 2 + 1) := by
    set s := 2 ^ (L / 2 + 1)
    have hle : 2 * n ≤ s * s := by
      have h2n : 2 * n = 2 ^ (L + 1) := by dsimp [n]; ring
      rw [h2n]; dsimp [s]; rw [← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    by_contra hgt
    push Not at hgt
    have h1 : s + 1 ≤ Nat.sqrt (2 * n) := hgt
    have h2 : Nat.sqrt (2 * n) * Nat.sqrt (2 * n) ≤ 2 * n := Nat.sqrt_le (2 * n)
    have h3 : (s + 1) * (s + 1) ≤ Nat.sqrt (2 * n) * Nat.sqrt (2 * n) := Nat.mul_le_mul h1 h1
    nlinarith
  have h2n_eq : 2 * n = 2 ^ (L + 1) := by dsimp [n]; ring
  have hoverhead : L + (L + 1) * 2 ^ (L / 2 + 1) ≤ n / 3 := by
    have h3 := three_mul_dyadic_overhead_le hL
    dsimp [n]; omega
  have hchain : 2 ^ (2 * n) < 2 ^ (n / 3 + 2 * (2 * n / 3) + (L + 1) * P) := by
    calc
      2 ^ (2 * n) = 4 ^ n := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      _ < n * Nat.centralBinom n := hfour
      _ ≤ n * ((2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) * (2 * n) ^ P) :=
            Nat.mul_le_mul_left n hcb
      _ ≤ 2 ^ L * ((2 ^ (L + 1)) ^ (2 ^ (L / 2 + 1)) * 4 ^ (2 * n / 3) * (2 ^ (L + 1)) ^ P) := by
            rw [← h2n_eq]
            gcongr
      _ = 2 ^ (L + (L + 1) * 2 ^ (L / 2 + 1) + 2 * (2 * n / 3) + (L + 1) * P) := by
            rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_mul,
              ← pow_add, ← pow_add, ← pow_add]
            ac_rfl
      _ ≤ 2 ^ (n / 3 + 2 * (2 * n / 3) + (L + 1) * P) := by
            refine Nat.pow_le_pow_right (by norm_num) ?_
            omega
  have hexp : 2 * n < n / 3 + 2 * (2 * n / 3) + (L + 1) * P :=
    (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hchain
  -- Since `n / 3 + 2 * (2 * n / 3) <= 5 * n / 3`, we get `n <= 3 * (L + 1) * P <= 6 * L * P`.
  have h3 : n ≤ 3 * ((L + 1) * P) := by omega
  have h3' : n ≤ 3 * (L + 1) * P := by simpa [mul_assoc] using h3
  have h6 : 3 * (L + 1) ≤ 6 * L := by omega
  exact h3'.trans (Nat.mul_le_mul_right P h6)

/-- Real-valued prime-interval density lower bound: for `L >= 14`,
`2^L / (6 * L) <= (primesInDyadic L).card`. -/
theorem primesInDyadic_card_ge {L : ℕ} (hL : 14 ≤ L) :
    (2 : ℝ) ^ L / (6 * (L : ℝ)) ≤ ((primesInDyadic L).card : ℝ) := by
  have hLpos : (0 : ℝ) < 6 * (L : ℝ) := by
    have : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
    linarith
  rw [div_le_iff₀ hLpos]
  have hnat := two_pow_le_six_mul_card_primesInDyadic hL
  have hR : ((2 ^ L : ℕ) : ℝ) ≤ ((6 * L * (primesInDyadic L).card : ℕ) : ℝ) := by
    exact_mod_cast hnat
  push_cast at hR
  linarith

theorem primesInDyadic_card_pos {L : ℕ} (hL : 14 ≤ L) : 0 < (primesInDyadic L).card := by
  have h := two_pow_le_six_mul_card_primesInDyadic hL
  have h2 : 0 < 2 ^ L := by positivity
  by_contra h0
  push Not at h0
  have hzero : (primesInDyadic L).card = 0 := Nat.le_zero.mp h0
  rw [hzero, mul_zero] at h
  omega

/-! ### Part 3: Lemma 2.5 (Random-Prime Collision Bound) -/

/-- OpenAI `[138]` Lemma 2.5 (with explicit constants `K = 6, L_* = 14`, zero PNT dependency):
for `L >= 14` and any nonzero `D : Int` with `D.natAbs < 2^B`, the fraction of primes
`p in [2^L, 2^(L+1))` dividing `D` is at most `6 * B * L / 2^L`. -/
theorem random_prime_collision_bound {L B : ℕ} (hL : 14 ≤ L) {D : ℤ}
    (hD : D ≠ 0) (hB : D.natAbs < 2 ^ B) :
    (((primesInDyadic L).filter fun p : ℕ => (p : ℤ) ∣ D).card : ℝ) /
        ((primesInDyadic L).card : ℝ) ≤
      6 * (B : ℝ) * (L : ℝ) / (2 : ℝ) ^ L := by
  have hsub : (primesInDyadic L).filter (fun p : ℕ => (p : ℤ) ∣ D) ⊆ D.natAbs.primeFactors := by
    intro p hp
    obtain ⟨hpD, hdvd⟩ := Finset.mem_filter.mp hp
    have hpr : p.Prime := (Finset.mem_filter.mp hpD).2
    have hnat_dvd : p ∣ D.natAbs := Int.natCast_dvd.mp hdvd
    exact Nat.mem_primeFactors.mpr ⟨hpr, hnat_dvd, Int.natAbs_ne_zero.mpr hD⟩
  have hnum_nat : ((primesInDyadic L).filter fun p : ℕ => (p : ℤ) ∣ D).card ≤ B :=
    (Finset.card_le_card hsub).trans (Nat.le_of_lt (card_primeFactors_lt_bits hD hB))
  have hnum : (((primesInDyadic L).filter fun p : ℕ => (p : ℤ) ∣ D).card : ℝ) ≤ (B : ℝ) := by
    exact_mod_cast hnum_nat
  have hden := primesInDyadic_card_ge hL
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  calc
    (((primesInDyadic L).filter fun p : ℕ => (p : ℤ) ∣ D).card : ℝ) /
        ((primesInDyadic L).card : ℝ)
        ≤ (B : ℝ) / ((2 : ℝ) ^ L / (6 * (L : ℝ))) :=
          div_le_div₀ (Nat.cast_nonneg B) hnum (by positivity) hden
    _ = 6 * (B : ℝ) * (L : ℝ) / (2 : ℝ) ^ L := by
          field_simp [h2pos.ne', hLpos.ne']

/-- Collision bound for two distinct positive integers `X != Y` bounded by `2^(b * n)`
(ZERO factoring of `X` or `Y`!). -/
theorem distinct_pos_collision_bound {L b n : ℕ} (hL : 14 ≤ L) {X Y : ℕ}
    (hne : X ≠ Y) (hX : X < 2 ^ (b * n)) (hY : Y < 2 ^ (b * n)) :
    (((primesInDyadic L).filter fun p : ℕ => (p : ℤ) ∣ (X : ℤ) - (Y : ℤ)).card : ℝ) /
        ((primesInDyadic L).card : ℝ) ≤
      6 * ((b * n : ℕ) : ℝ) * (L : ℝ) / (2 : ℝ) ^ L := by
  have hD : (X : ℤ) - (Y : ℤ) ≠ 0 := by omega
  have habs : ((X : ℤ) - (Y : ℤ)).natAbs < 2 ^ (b * n) := by omega
  exact random_prime_collision_bound hL hD habs

/-! ### Part 4: Rational-Cleared Multiplicative Discrepancy Theorem (M3 Vector 4, No Factoring!) -/

/-- Rational-cleared exact integer discrepancy for flipped Subset Product pairs with
combined multiplicity `mu_i in {0, 1, 2}`:
`D = (prod_{i not in F} a_i^{mu_i} * prod_{i in F} a_i^{2 - mu_i}) - t * prod_{i in F} a_i`.
Notice:
- Completely independent of any prime `P` and requires ZERO factoring of `a_i` or `t`!
- Avoids rational fractions by multiplying through by `prod_{i in F} a_i^2`? Wait:
  for `i in F`, `a_i^{2 - mu_i} / a_i = a_i^{1 - mu_i}` matches `a_i^{-mu_i} * a_i`, so
  `D = (prod_{i in F} a_i) * (prod_{i not in F} a_i^{mu_i} * prod_{i in F} a_i^{1 - mu_i} - t)`! -/
def multDiscrepancy {n : ℕ} (a : Fin n → ℕ) (t : ℕ) (F : Finset (Fin n))
    (μ : Fin n → ℕ) : ℤ :=
  ((∏ i : Fin n, a i ^ (if i ∈ F then 2 - μ i else μ i) : ℕ) : ℤ) -
    ((t * ∏ i ∈ F, a i : ℕ) : ℤ)

lemma multDiscrepancy_def {n : ℕ} (a : Fin n → ℕ) (t : ℕ) (F : Finset (Fin n))
    (μ : Fin n → ℕ) :
    multDiscrepancy a t F μ =
      ((∏ i : Fin n, a i ^ (if i ∈ F then 2 - μ i else μ i) : ℕ) : ℤ) -
        ((t * ∏ i ∈ F, a i : ℕ) : ℤ) := by rfl

/-- Bit-length bound on `multDiscrepancy`: if `a_i < 2^b` and `t < 2^b`, then
`|multDiscrepancy a t F mu| < 2^((2*n + 1) * b)`. -/
theorem multDiscrepancy_natAbs_lt {n b : ℕ} (hb : 1 ≤ b) {a : Fin n → ℕ} {t : ℕ}
    (ha : ∀ i, a i < 2 ^ b) (ht : t < 2 ^ b)
    (F : Finset (Fin n)) {μ : Fin n → ℕ} (hμ : ∀ i, μ i ≤ 2) :
    (multDiscrepancy a t F μ).natAbs < 2 ^ ((2 * n + 1) * b) := by
  have h1 : ∏ i : Fin n, a i ^ (if i ∈ F then 2 - μ i else μ i) < 2 ^ ((2 * n + 1) * b) := by
    have hprod_le : ∏ i : Fin n, a i ^ (if i ∈ F then 2 - μ i else μ i) ≤
        ∏ _i : Fin n, (2 ^ b) ^ 2 := by
      refine Finset.prod_le_prod fun i _ => ?_
      have hexp : (if i ∈ F then 2 - μ i else μ i) ≤ 2 := by
        split_ifs <;> have := hμ i <;> omega
      calc
        a i ^ (if i ∈ F then 2 - μ i else μ i)
            ≤ (2 ^ b) ^ (if i ∈ F then 2 - μ i else μ i) :=
              Nat.pow_le_pow_left (le_of_lt (ha i)) _
        _ ≤ (2 ^ b) ^ 2 := Nat.pow_le_pow_right (by positivity) hexp
    have hpow_lt : ∏ _i : Fin n, (2 ^ b) ^ 2 ≤ 2 ^ (2 * n * b) := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
      exact Nat.pow_le_pow_right (by norm_num) (by ring_nf; rfl)
    calc
      ∏ i : Fin n, a i ^ (if i ∈ F then 2 - μ i else μ i)
          ≤ 2 ^ (2 * n * b) := hprod_le.trans hpow_lt
      _ < 2 ^ ((2 * n + 1) * b) := by
            refine Nat.pow_lt_pow_right (by norm_num) ?_
            nlinarith
  have h2 : t * ∏ i ∈ F, a i < 2 ^ ((2 * n + 1) * b) := by
    have hF_le : ∏ i ∈ F, a i ≤ 2 ^ (n * b) := by
      calc
        ∏ i ∈ F, a i ≤ ∏ _i ∈ F, 2 ^ b :=
          Finset.prod_le_prod fun i _ => le_of_lt (ha i)
        _ = (2 ^ b) ^ F.card := by simp
        _ = 2 ^ (b * F.card) := by rw [← pow_mul]
        _ ≤ 2 ^ (n * b) := by
              refine Nat.pow_le_pow_right (by norm_num) ?_
              have hFc : F.card ≤ n := by simpa using F.card_le_univ
              nlinarith
    calc
      t * ∏ i ∈ F, a i < 2 ^ b * 2 ^ (n * b) := by
        have hpos : 0 < 2 ^ (n * b) := by positivity
        calc
          t * ∏ i ∈ F, a i ≤ t * 2 ^ (n * b) := Nat.mul_le_mul_left t hF_le
          _ < 2 ^ b * 2 ^ (n * b) := Nat.mul_lt_mul_of_pos_right ht hpos
      _ = 2 ^ ((n + 1) * b) := by rw [← pow_add]; congr 1; ring
      _ ≤ 2 ^ ((2 * n + 1) * b) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  unfold multDiscrepancy
  omega

/-- Exactness of `multDiscrepancy` on disjoint masks (`mu = 1_J`, `I = symmDiff J F`):
when all `a_i > 0`, `multDiscrepancy a t F (1_J) = 0 <-> prod_{i in symmDiff J F} a_i = t`. -/
theorem multDiscrepancy_eq_zero_iff_symmDiff {n : ℕ} {a : Fin n → ℕ}
    (hapos : ∀ i, 0 < a i) (t : ℕ) (F J : Finset (Fin n)) :
    multDiscrepancy a t F (fun i => if i ∈ J then 1 else 0) = 0 ↔
      ∏ i ∈ symmDiff J F, a i = t := by
  have hlhs : ∏ i : Fin n, a i ^ (if i ∈ F then 2 - (if i ∈ J then 1 else 0)
        else (if i ∈ J then 1 else 0)) =
      (∏ i ∈ symmDiff J F, a i) * (∏ i ∈ F, a i) := by
    have hrewrite : ∀ i : Fin n,
        a i ^ (if i ∈ F then 2 - (if i ∈ J then 1 else 0) else (if i ∈ J then 1 else 0)) =
        (if i ∈ symmDiff J F then a i else 1) * (if i ∈ F then a i else 1) := by
      intro i
      by_cases hiF : i ∈ F <;> by_cases hiJ : i ∈ J
      · have hnot : i ∉ symmDiff J F := by simp [Finset.mem_symmDiff, hiF, hiJ]
        simp [hiF, hiJ, hnot]
      · have hmem : i ∈ symmDiff J F := by simp [Finset.mem_symmDiff, hiF, hiJ]
        simp [hiF, hiJ, hmem, sq]
      · have hmem : i ∈ symmDiff J F := by simp [Finset.mem_symmDiff, hiF, hiJ]
        simp [hiF, hiJ, hmem]
      · have hnot : i ∉ symmDiff J F := by simp [Finset.mem_symmDiff, hiF, hiJ]
        simp [hiF, hiJ, hnot]
    simp_rw [hrewrite, Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter]
  unfold multDiscrepancy
  rw [hlhs, sub_eq_zero, Int.natCast_inj]
  have hFpos : 0 < ∏ i ∈ F, a i := Finset.prod_pos fun i _ => hapos i
  exact mul_right_cancel_iff_of_pos hFpos

/-- Core M3 Vector 4 Theorem (NO factoring of `a_i` or `t`!):
If `P` is prime, `g : ZMod P` is nonzero with `g^(dlog i) = a i (mod P)` and `g^rho = t (mod P)`,
and the flipped discrete-log equation holds modulo `P - 1`:
  `sum_i (if i in F then -mu_i else mu_i) * dlog_i == rho - sum_{i in F} dlog_i  (mod P - 1)`,
then `P` divides the `P`-independent exact integer `multDiscrepancy a t F mu`! -/
theorem multDiscrepancy_dvd_of_dlog_eq {n P : ℕ} [Fact P.Prime]
    (a : Fin n → ℕ) (t : ℕ) (F : Finset (Fin n)) {μ : Fin n → ℕ} (hμ : ∀ i, μ i ≤ 2)
    (g : ZMod P) (hg : g ≠ 0) (dlog : Fin n → ℕ) (rho : ℕ)
    (hdlog : ∀ i, g ^ dlog i = (a i : ZMod P))
    (hrho : g ^ rho = (t : ZMod P))
    (hcong : (∑ i : Fin n, (if i ∈ F then -(μ i : ℤ) else (μ i : ℤ)) * (dlog i : ℤ)) ≡
      (rho : ℤ) - ∑ i ∈ F, (dlog i : ℤ) [ZMOD ((P - 1 : ℕ) : ℤ)]) :
    (P : ℤ) ∣ multDiscrepancy a t F μ := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  unfold multDiscrepancy
  push_cast
  rw [sub_eq_zero]
  -- Rewrite both sides in `ZMod P` as powers of `g`:
  have hLHS : (∏ i : Fin n, (a i : ZMod P) ^ (if i ∈ F then 2 - μ i else μ i)) =
      g ^ (∑ i : Fin n, (if i ∈ F then 2 - μ i else μ i) * dlog i) := by
    calc
      ∏ i : Fin n, (a i : ZMod P) ^ (if i ∈ F then 2 - μ i else μ i)
          = ∏ i : Fin n, g ^ ((if i ∈ F then 2 - μ i else μ i) * dlog i) := by
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [← hdlog i, ← pow_mul, mul_comm]
      _ = g ^ (∑ i : Fin n, (if i ∈ F then 2 - μ i else μ i) * dlog i) :=
            Finset.prod_pow_eq_pow_sum _ _ _
  have hRHS : (t : ZMod P) * (∏ i ∈ F, (a i : ZMod P)) =
      g ^ (rho + ∑ i ∈ F, dlog i) := by
    calc
      (t : ZMod P) * (∏ i ∈ F, (a i : ZMod P))
          = g ^ rho * (∏ i ∈ F, g ^ dlog i) := by
            rw [← hrho]
            congr 1
            exact Finset.prod_congr rfl fun i _ => (hdlog i).symm
      _ = g ^ rho * g ^ (∑ i ∈ F, dlog i) := by rw [Finset.prod_pow_eq_pow_sum]
      _ = g ^ (rho + ∑ i ∈ F, dlog i) := (pow_add g _ _).symm
  rw [hLHS, hRHS]
  -- Compare the two natural-number exponents modulo `P - 1`:
  set E₁ : ℕ := ∑ i : Fin n, (if i ∈ F then 2 - μ i else μ i) * dlog i
  set E₂ : ℕ := rho + ∑ i ∈ F, dlog i
  have hE_eq : (E₁ : ℤ) ≡ (E₂ : ℤ) [ZMOD ((P - 1 : ℕ) : ℤ)] := by
    have hE1_int : (E₁ : ℤ) =
        (∑ i : Fin n, (if i ∈ F then -(μ i : ℤ) else (μ i : ℤ)) * (dlog i : ℤ)) +
          2 * ∑ i ∈ F, (dlog i : ℤ) := by
      have hterm : ∀ i : Fin n,
          (((if i ∈ F then 2 - μ i else μ i) * dlog i : ℕ) : ℤ) =
          (if i ∈ F then -(μ i : ℤ) else (μ i : ℤ)) * (dlog i : ℤ) +
            if i ∈ F then 2 * (dlog i : ℤ) else 0 := by
        intro i
        by_cases hi : i ∈ F
        · have hle : μ i ≤ 2 := hμ i
          simp only [hi, ↓reduceIte, Nat.cast_mul, Nat.cast_sub hle, Nat.cast_ofNat]
          ring
        · simp only [hi, ↓reduceIte, Nat.cast_mul, add_zero]
      dsimp only [E₁]
      rw [Nat.cast_sum]
      rw [Finset.sum_congr rfl fun i _ => hterm i]
      rw [Finset.sum_add_distrib]
      congr 1
      rw [← Finset.sum_filter]
      have hfilt : Finset.univ.filter (· ∈ F) = F := by ext i; simp
      rw [hfilt, ← Finset.mul_sum]
    rw [hE1_int]
    have hstep := hcong.add_right (2 * ∑ i ∈ F, (dlog i : ℤ))
    have hring : (rho : ℤ) - ∑ i ∈ F, (dlog i : ℤ) + 2 * ∑ i ∈ F, (dlog i : ℤ) = (E₂ : ℤ) := by
      dsimp only [E₂]; push_cast; ring
    rwa [hring] at hstep
  have hE_nat : E₁ ≡ E₂ [MOD (P - 1)] := Int.natCast_modEq_iff.mp hE_eq
  -- By Fermat's Little Theorem (`g^(P - 1) = 1`), congruent exponents mod `P - 1` match.
  have hfermat : g ^ (P - 1) = 1 := ZMod.pow_card_sub_one_eq_one hg
  have hpow_mod : ∀ m : ℕ, g ^ m = g ^ (m % (P - 1)) := fun m => by
    conv_lhs => rw [← Nat.div_add_mod m (P - 1)]
    rw [pow_add, pow_mul, hfermat, one_pow, one_mul]
  rw [hpow_mod E₁, hpow_mod E₂, hE_nat]

/-- Combined rational-cleared multiplicative prime-collision theorem (M3 Vector 4):
For fixed `a_i, t < 2^b` (`1 <= b`), flip `F`, and multiplicity vector `mu_i <= 2` whose
exact rational-cleared discrepancy `D = multDiscrepancy a t F mu` is nonzero, at most a
`6 * (2*n + 1) * b * L / 2^L` fraction of primes `P in [2^L, 2^(L+1))` (`L >= 14`) can have
`P | D` (and hence can satisfy the reduced discrete-log congruence modulo `P - 1`)! -/
theorem multDiscrepancy_prime_collision_bound {L n b : ℕ} (hL : 14 ≤ L) (hb : 1 ≤ b)
    {a : Fin n → ℕ} {t : ℕ} (ha : ∀ i, a i < 2 ^ b) (ht : t < 2 ^ b)
    (F : Finset (Fin n)) {μ : Fin n → ℕ} (hμ : ∀ i, μ i ≤ 2)
    (hD : multDiscrepancy a t F μ ≠ 0) :
    (((primesInDyadic L).filter fun p : ℕ => (p : ℤ) ∣ multDiscrepancy a t F μ).card : ℝ) /
        ((primesInDyadic L).card : ℝ) ≤
      6 * (((2 * n + 1) * b : ℕ) : ℝ) * (L : ℝ) / (2 : ℝ) ^ L := by
  have habs := multDiscrepancy_natAbs_lt hb ha ht F hμ
  exact random_prime_collision_bound hL hD habs

end Papers.subset_sum_product_0488
