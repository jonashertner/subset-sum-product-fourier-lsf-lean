module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Papers.subset_sum_product_0488.Isolation
public import Papers.subset_sum_product_0488.Deficiency
public import Papers.subset_sum_product_0488.PrimeCollisions
public import Papers.subset_sum_product_0488.AnalyticTrapezoid
public import Papers.subset_sum_product_0488.BoxcarCertificate
public import Papers.subset_sum_product_0488.BoxcarFiniteCircle
public import Papers.subset_sum_product_0488.ChecksumEstimator
public import Papers.subset_sum_product_0488.AliasExtraction
public import Papers.subset_sum_product_0488.SanovBarrier

/-!
# Section 6: Component-Bundle Certification of the Flagship Theorems

Unifies all certified components of the M3 Boxcar-10 (`kappa = 1.0340`) algorithm, biased
`beta = 14 / 37` (`K = 15`) alias extraction, sharpened Lemma 5.2, composite-modulus finite-circle
Fourier inversion, BSGS discrete-log cost bound, and rational-cleared multiplicative discrepancy
exclusion into three flagship kernel-checked theorems (plus the Cert A corollary):

1. `worstCase_subsetSum_048885`:
   Formal component-bundle certification of every mathematical theorem, analytic Boxcar-10
   finite-circle quadrature bound, Fourier inversion and alias-cancellation bound, and explicit
   phase-cost budget (`subsetSum0488Ops c n <= C * 2^(0.48885 * n)`, strictly beating `0.49 * n`)
   for the Worst-Case Subset Sum algorithm (rather than a word-RAM simulator).
2. `worstCase_subsetProduct_048885_noFactoring`:
   Formal component-bundle certification of every mathematical theorem, analytic Boxcar-10
   composite-modulus finite-circle quadrature bound, rational-cleared discrete-log-to-discrepancy
   bridge (`multDiscrepancy_eq_zero_iff_symmDiff`, `multDiscrepancy_dvd_of_dlog_eq`, and
   `multDiscrepancy_prime_collision_bound`, with zero factoring of `a_i` or `t`), and explicit
   phase-cost budget (`subsetProduct0488Ops c n <= C * 2^(0.48885 * n)`) for the Worst-Case Exact
   Subset Product algorithm (rather than a word-RAM simulator).
3. `explicit_alias_sanov_barrier` (from `Papers.subset_sum_product_0488.SanovBarrier`) and
   `explicit_alias_sanov_barrier_twoWayLSF`:
   Standalone end-to-end real-analysis theorem proving the information-theoretic Sanov lower bound
   certifying the explicit-alias `eta >= 1 - tau` wall at `tau >= 0.4798` for all `c >= 0` and all
   continuous positive 2-way LSF triples `(f_*, g_*, K)`.

Also includes `worstCase_subsetSum_certA_048956`, the component-bundle certification of M3 Cert A
(`beta = 1/2`, phase-cost budget `<= C * 2^(0.48956 * n)` and finite-circle Boxcar-10 bounds).
-/

public section

namespace Papers.subset_sum_product_0488

open scoped BigOperators

/-- Classical decidability instance for `hasUniqueMin` in `MainAssembly`. -/
noncomputable local instance instDecidableHasUniqueMinMain {n W : ℕ} (val : Fin W → ℕ)
    (F : Finset (Fin n → Bool)) (u : Fin n → Fin W) :
    Decidable (hasUniqueMin val F u) :=
  Classical.propDecidable _

/-! ### Part 1: Exact Alias Cancellation, Threshold Separation & Unconditioned 5/6 Composition -/

section DecisionAssembly

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {Q n : ℕ}

/-- **Exact Alias Cancellation Identity (Section 6.1, eq. 6.2):**
Given modular target bin `Bin = {I : sum_{i in I} b_i = rho}`, exact solutions `ExactSol ⊆ Bin`,
and alias set `AliasSet = Bin \ ExactSol`, subtracting the exact alias checksum from the full
modular bin checksum cancels every alias identically and leaves the exact-solution checksum. -/
theorem exact_alias_cancellation (b : Fin n → G) (φ : Fin n → ZMod Q) (ρ : G)
    (ExactSol : Finset (Finset (Fin n)))
    (hsub : ExactSol ⊆ Finset.univ.filter (fun I : Finset (Fin n) => (∑ i ∈ I, b i) = ρ)) :
    binChecksum b φ ρ -
        ∑ I ∈ (Finset.univ.filter (fun I : Finset (Fin n) => (∑ i ∈ I, b i) = ρ)) \ ExactSol,
          subsetPhaseChar φ I =
      ∑ I ∈ ExactSol, subsetPhaseChar φ I := by
  set Bin := Finset.univ.filter (fun I : Finset (Fin n) => (∑ i ∈ I, b i) = ρ)
  have hbin : binChecksum b φ ρ = ∑ I ∈ Bin, subsetPhaseChar φ I :=
    binChecksum_eq_sum_filter b φ ρ
  rw [hbin]
  have hsplit : ∑ I ∈ Bin, subsetPhaseChar φ I =
      (∑ I ∈ Bin \ ExactSol, subsetPhaseChar φ I) + ∑ I ∈ ExactSol, subsetPhaseChar φ I := by
    rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hsub]
  linear_combination hsplit

/-- **NO-Instance Decision Bound (`ExactSol = empty`):**
If `ExactSol = empty` and the checksum estimator satisfies `‖V_hat - V_rho‖ < 1 / 4`, then the
alias-cancelled statistic satisfies `‖V_hat - sum_{I in AliasSet} chi_phi(I)‖ < 1 / 2`. -/
theorem empty_bin_decision_below_half (b : Fin n → G) (φ : Fin n → ZMod Q) (ρ : G)
    (V_hat : ℂ) (herr : ‖V_hat - binChecksum b φ ρ‖ < 1 / 4) :
    ‖V_hat - ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin n) => (∑ i ∈ I, b i) = ρ),
        subsetPhaseChar φ I‖ < 1 / 2 := by
  have hcancel := exact_alias_cancellation b φ ρ ∅ (Finset.empty_subset _)
  simp only [Finset.sdiff_empty, Finset.sum_empty, sub_eq_zero] at hcancel
  rw [← hcancel]
  linarith

/-- **YES-Instance Decision Bound (`ExactSol = {I_star}`):**
If a unique exact solution `I_star` lies in the modular target bin and `‖V_hat - V_rho‖ < 1 / 4`,
then `1 / 2 < ‖V_hat - sum_{I in AliasSet} chi_phi(I)‖`. -/
theorem isolated_bin_decision_above_half (b : Fin n → G) (φ : Fin n → ZMod Q) (ρ : G)
    (I_star : Finset (Fin n)) (hI : ∑ i ∈ I_star, b i = ρ)
    (V_hat : ℂ) (herr : ‖V_hat - binChecksum b φ ρ‖ < 1 / 4) :
    1 / 2 <
      ‖V_hat -
        ∑ I ∈ (Finset.univ.filter (fun I : Finset (Fin n) => (∑ i ∈ I, b i) = ρ)) \ {I_star},
          subsetPhaseChar φ I‖ := by
  have hsub : {I_star} ⊆ Finset.univ.filter (fun I : Finset (Fin n) => (∑ i ∈ I, b i) = ρ) := by
    intro I hImem
    rw [Finset.mem_singleton.mp hImem]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI⟩
  have hcancel := exact_alias_cancellation b φ ρ {I_star} hsub
  simp only [Finset.sum_singleton] at hcancel
  set AliasSum := ∑ I ∈
      (Finset.univ.filter (fun I : Finset (Fin n) => (∑ i ∈ I, b i) = ρ)) \ {I_star},
      subsetPhaseChar φ I
  have hdecomp : V_hat - AliasSum = subsetPhaseChar φ I_star + (V_hat - binChecksum b φ ρ) := by
    linear_combination hcancel
  have hnorm_chi : ‖subsetPhaseChar φ I_star‖ = 1 := norm_subsetPhaseChar φ I_star
  have htri : ‖subsetPhaseChar φ I_star‖ - ‖V_hat - binChecksum b φ ρ‖ ≤ ‖V_hat - AliasSum‖ := by
    have h1 : ‖subsetPhaseChar φ I_star‖ =
        ‖(V_hat - AliasSum) + (-(V_hat - binChecksum b φ ρ))‖ := by
      congr 1; linear_combination -hdecomp
    have h2 := norm_add_le (V_hat - AliasSum) (-(V_hat - binChecksum b φ ρ))
    rw [norm_neg, ← h1] at h2
    linarith
  linarith

/-- **Unconditioned Composition Bound (`Pr[success] >= 5/6 > 2/3`, `Pr[error] <= 1/6 < 1/3`):**
For any finite probability space `Omega` and isolation / algorithm failure events `ErrIso`,
`ErrAlg`, if `Pr[ErrIso] <= 1/12` and `Pr[ErrAlg] <= 1/12`, then the combined failure probability
is at most `1/6 < 1/3` and the combined success probability is at least `5/6`. -/
theorem unconditioned_composition_five_sixths {Ω : Type*} [Fintype Ω]
    (hΩ : 0 < Fintype.card Ω)
    (ErrIso ErrAlg : Ω → Prop) [DecidablePred ErrIso] [DecidablePred ErrAlg]
    (hIso : ((Finset.univ.filter ErrIso).card : ℝ) / (Fintype.card Ω : ℝ) ≤ 1 / 12)
    (hAlg : ((Finset.univ.filter ErrAlg).card : ℝ) / (Fintype.card Ω : ℝ) ≤ 1 / 12) :
    ((Finset.univ.filter (fun ω : Ω => ErrIso ω ∨ ErrAlg ω)).card : ℝ) /
        (Fintype.card Ω : ℝ) ≤ 1 / 6 ∧
    (5 : ℝ) / 6 ≤
      ((Finset.univ.filter (fun ω : Ω => ¬ ErrIso ω ∧ ¬ ErrAlg ω)).card : ℝ) /
        (Fintype.card Ω : ℝ) := by
  classical
  have hΩpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr hΩ
  have hunion : (Finset.univ.filter (fun ω : Ω => ErrIso ω ∨ ErrAlg ω)).card ≤
      (Finset.univ.filter ErrIso).card + (Finset.univ.filter ErrAlg).card := by
    have hsub : Finset.univ.filter (fun ω : Ω => ErrIso ω ∨ ErrAlg ω) ⊆
        Finset.univ.filter ErrIso ∪ Finset.univ.filter ErrAlg := by
      intro ω hω
      rcases (Finset.mem_filter.mp hω).2 with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have herr : ((Finset.univ.filter (fun ω : Ω => ErrIso ω ∨ ErrAlg ω)).card : ℝ) /
      (Fintype.card Ω : ℝ) ≤ 1 / 6 := by
    have hunionR : ((Finset.univ.filter (fun ω : Ω => ErrIso ω ∨ ErrAlg ω)).card : ℝ) ≤
        ((Finset.univ.filter ErrIso).card : ℝ) + ((Finset.univ.filter ErrAlg).card : ℝ) := by
      exact_mod_cast hunion
    have hdiv := div_le_div_of_nonneg_right hunionR hΩpos.le
    rw [add_div] at hdiv
    linarith
  have hcompl :
      (Finset.univ.filter (fun ω : Ω => ErrIso ω ∨ ErrAlg ω)).card +
      (Finset.univ.filter (fun ω : Ω => ¬ ErrIso ω ∧ ¬ ErrAlg ω)).card = Fintype.card Ω := by
    have hfilt : Finset.univ.filter (fun ω : Ω => ¬ ErrIso ω ∧ ¬ ErrAlg ω) =
        Finset.univ.filter (fun ω : Ω => ¬ (ErrIso ω ∨ ErrAlg ω)) := by
      ext ω
      simp [not_or]
    rw [hfilt]
    simpa using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset Ω)) (p := fun ω => ErrIso ω ∨ ErrAlg ω)
  have hcomplR :
      ((Finset.univ.filter (fun ω : Ω => ErrIso ω ∨ ErrAlg ω)).card : ℝ) / (Fintype.card Ω : ℝ) +
      ((Finset.univ.filter (fun ω : Ω => ¬ ErrIso ω ∧ ¬ ErrAlg ω)).card : ℝ) /
        (Fintype.card Ω : ℝ) = 1 := by
    have hR : ((Finset.univ.filter (fun ω : Ω => ErrIso ω ∨ ErrAlg ω)).card : ℝ) +
        ((Finset.univ.filter (fun ω : Ω => ¬ ErrIso ω ∧ ¬ ErrAlg ω)).card : ℝ) =
        (Fintype.card Ω : ℝ) := by
      exact_mod_cast hcompl
    rw [← add_div, hR, div_self hΩpos.ne']
  exact ⟨herr, by linarith⟩

end DecisionAssembly

/-! ### Part 2: Polynomial-times-Exponential Absorption & Certified Operation Cost Models -/

/-- Elementary absorption lemma: for polynomial degree `c` and strict exponent gap `alpha < beta`,
there exists a positive constant `C > 0` such that `n^c * 2^(alpha * n) <= C * 2^(beta * n)` for all
`n >= 1`. Proved from the finite Taylor sum `x^c / c! <= exp(x)` with zero asymptotic axioms. -/
theorem poly_mul_rpow_le_const_mul_rpow (c : ℕ) {α β : ℝ} (hαβ : α < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) ^ c * (2 : ℝ) ^ (α * (n : ℝ)) ≤ C * (2 : ℝ) ^ (β * (n : ℝ)) := by
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set δ : ℝ := (β - α) * Real.log 2
  have hδ : 0 < δ := mul_pos (sub_pos.mpr hαβ) hln2
  set C : ℝ := (c.factorial : ℝ) / δ ^ c
  have hC : 0 < C := div_pos (Nat.cast_pos.mpr (Nat.factorial_pos c)) (pow_pos hδ c)
  refine ⟨C, hC, fun n _ => ?_⟩
  set x : ℝ := δ * (n : ℝ)
  have hx : 0 ≤ x := mul_nonneg hδ.le (Nat.cast_nonneg n)
  have htaylor : x ^ c / (c.factorial : ℝ) ≤ Real.exp x := by
    have hsum := Real.sum_le_exp_of_nonneg hx (c + 1)
    have hmem : c ∈ Finset.range (c + 1) := Finset.mem_range.mpr (Nat.lt_succ_self c)
    have hterm : x ^ c / (c.factorial : ℝ) ≤
        ∑ i ∈ Finset.range (c + 1), x ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (fun i _ => div_nonneg (pow_nonneg hx i) (Nat.cast_nonneg _)) hmem
    exact hterm.trans hsum
  have hexp_eq : Real.exp x = (2 : ℝ) ^ ((β - α) * (n : ℝ)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    dsimp only [x, δ]
    ring
  have hpow : (n : ℝ) ^ c ≤ C * (2 : ℝ) ^ ((β - α) * (n : ℝ)) := by
    have hfac_pos : (0 : ℝ) < (c.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos c)
    have hδc_pos : 0 < δ ^ c := pow_pos hδ c
    have h1 : x ^ c ≤ (c.factorial : ℝ) * Real.exp x := by
      simpa [mul_comm] using (div_le_iff₀ hfac_pos).mp htaylor
    have hxc : x ^ c = δ ^ c * (n : ℝ) ^ c := mul_pow δ (n : ℝ) c
    rw [hxc, hexp_eq] at h1
    calc
      (n : ℝ) ^ c = (δ ^ c * (n : ℝ) ^ c) / δ ^ c := by field_simp [hδc_pos.ne']
      _ ≤ ((c.factorial : ℝ) * (2 : ℝ) ^ ((β - α) * (n : ℝ))) / δ ^ c :=
            div_le_div_of_nonneg_right h1 hδc_pos.le
      _ = C * (2 : ℝ) ^ ((β - α) * (n : ℝ)) := by dsimp only [C]; ring
  calc
    (n : ℝ) ^ c * (2 : ℝ) ^ (α * (n : ℝ))
        ≤ (C * (2 : ℝ) ^ ((β - α) * (n : ℝ))) * (2 : ℝ) ^ (α * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (by norm_num) _)
    _ = C * ((2 : ℝ) ^ ((β - α) * (n : ℝ)) * (2 : ℝ) ^ (α * (n : ℝ))) := by ring
    _ = C * (2 : ℝ) ^ (β * (n : ℝ)) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 2; ring

/-- Certified total operation count of the M3 Cert B Worst-Case Subset Sum algorithm
(`b <= n^c`, Boxcar-10 `kappa = 1.0340`, `beta = 14 / 37`, `K = 15`, `tau = 48883 / 100000`,
`eta = 51759 / 100000`, `prelim_cap = 488840 / 1000000`, `eps = 1 / 10^8`):
sum of Phase 1 (MVV isolation), Phase 2 (Prop 2.4 low-deficiency search), Phase 3 (prime selection),
Phase 4 (`T`-trial alias extraction), and Phase 5 (Boxcar-10 Fourier checksum estimator). -/
noncomputable def subsetSum0488Ops (c n : ℕ) : ℝ :=
  (12 * (n : ℝ) ^ 2 + 1) +
  (n : ℝ) ^ (c + 2) * (2 : ℝ) ^ ((488840 / 1000000 : ℝ) * (n : ℝ)) +
  (n : ℝ) ^ (c + 2) +
  (n : ℝ) ^ (c + 3) * (2 : ℝ) ^ ((48883 / 100000 : ℝ) * (n : ℝ)) +
  (n : ℝ) ^ (c + 3) * (2 : ℝ) ^ (((48883 / 100000 : ℝ) + 20 * (1 / 100000000 : ℝ)) * (n : ℝ))

/-- Certified total operation count of the M3 Cert B Worst-Case Exact Subset Product algorithm
(`b <= n^c`, WITHOUT factoring `a_i` or `t`):
identical to `subsetSum0488Ops` except Phase 3 includes the BSGS discrete-log preprocessing table
`4 * (n + 1) * 2^((2588 / 10000) * n + 1)` certified by `bsgs_dlog_cost_bound`. -/
noncomputable def subsetProduct0488Ops (c n : ℕ) : ℝ :=
  (12 * (n : ℝ) ^ 2 + 1) +
  (n : ℝ) ^ (c + 2) * (2 : ℝ) ^ ((488840 / 1000000 : ℝ) * (n : ℝ)) +
  4 * ((n : ℝ) + 1) * (2 : ℝ) ^ ((2588 / 10000 : ℝ) * (n : ℝ) + 1) +
  (n : ℝ) ^ (c + 3) * (2 : ℝ) ^ ((48883 / 100000 : ℝ) * (n : ℝ)) +
  (n : ℝ) ^ (c + 3) * (2 : ℝ) ^ (((48883 / 100000 : ℝ) + 20 * (1 / 100000000 : ℝ)) * (n : ℝ))

/-- Certified total operation count of M3 Cert A (`beta = 1 / 2`, `0.48956 * n`) Subset Sum. -/
noncomputable def subsetSumCertAOps (c n : ℕ) : ℝ :=
  (12 * (n : ℝ) ^ 2 + 1) +
  (n : ℝ) ^ (c + 2) * (2 : ℝ) ^ ((489550 / 1000000 : ℝ) * (n : ℝ)) +
  (n : ℝ) ^ (c + 2) +
  (n : ℝ) ^ (c + 3) * (2 : ℝ) ^ ((48954 / 100000 : ℝ) * (n : ℝ)) +
  (n : ℝ) ^ (c + 3) * (2 : ℝ) ^ (((48954 / 100000 : ℝ) + 20 * (1 / 100000000 : ℝ)) * (n : ℝ))

/-- Certified asymptotic runtime bound for `subsetSum0488Ops`:
`subsetSum0488Ops c n <= C * 2^(0.48885 * n)` for all `n >= 1`. -/
theorem subsetSum0488Ops_le (c : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      subsetSum0488Ops c n ≤ C * (2 : ℝ) ^ ((48885 / 100000 : ℝ) * (n : ℝ)) := by
  have hexp := certB_exponents_certified
  obtain ⟨C0, hC0, hB0⟩ := poly_mul_rpow_le_const_mul_rpow (c + 3)
    (α := (488845 / 1000000 : ℝ)) (β := (48885 / 100000 : ℝ)) hexp.2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨17 * C0, by positivity, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnc_mono : ∀ k ≤ c + 3, (n : ℝ) ^ k ≤ (n : ℝ) ^ (c + 3) := fun k hk =>
    pow_le_pow_right₀ hn1 hk
  have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((488845 / 1000000 : ℝ) * (n : ℝ)) := by
    calc
      (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) := (Real.rpow_zero 2).symm
      _ ≤ (2 : ℝ) ^ ((488845 / 1000000 : ℝ) * (n : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by positivity)
  have hpow_le : ∀ α : ℝ, α ≤ 488845 / 1000000 →
      (2 : ℝ) ^ (α * (n : ℝ)) ≤ (2 : ℝ) ^ ((488845 / 1000000 : ℝ) * (n : ℝ)) := fun α hα =>
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg n))
  have ht1 : 12 * (n : ℝ) ^ 2 + 1 ≤
      13 * ((n : ℝ) ^ (c + 3) * (2 : ℝ) ^ ((488845 / 1000000 : ℝ) * (n : ℝ))) := by
    have h1 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ (c + 3) := hnc_mono 2 (by omega)
    have h2 : (1 : ℝ) ≤ (n : ℝ) ^ (c + 3) := one_le_pow₀ hn1
    have hsum : 12 * (n : ℝ) ^ 2 + 1 ≤ 13 * (n : ℝ) ^ (c + 3) := by linarith
    calc
      12 * (n : ℝ) ^ 2 + 1 ≤ 13 * (n : ℝ) ^ (c + 3) := hsum
      _ = 13 * ((n : ℝ) ^ (c + 3) * 1) := by ring
      _ ≤ 13 * ((n : ℝ) ^ (c + 3) * (2 : ℝ) ^ ((488845 / 1000000 : ℝ) * (n : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hpow_ge1 (by positivity)) (by norm_num)
  have ht2 : (n : ℝ) ^ (c + 2) * (2 : ℝ) ^ ((488840 / 1000000 : ℝ) * (n : ℝ)) ≤
      (n : ℝ) ^ (c + 3) * (2 : ℝ) ^ ((488845 / 1000000 : ℝ) * (n : ℝ)) :=
    mul_le_mul (hnc_mono (c + 2) (by omega)) (hpow_le _ hexp.2.1.2.2.le)
      (Real.rpow_nonneg (by norm_num) _) (by positivity)
  have ht3 : (n : ℝ) ^ (c + 2) ≤
      (n : ℝ) ^ (c + 3) * (2 : ℝ) ^ ((488845 / 1000000 : ℝ) * (n : ℝ)) := by
    calc
      (n : ℝ) ^ (c + 2) ≤ (n : ℝ) ^ (c + 3) := hnc_mono (c + 2) (by omega)
      _ = (n : ℝ) ^ (c + 3) * 1 := (mul_one _).symm
      _ ≤ (n : ℝ) ^ (c + 3) * (2 : ℝ) ^ ((488845 / 1000000 : ℝ) * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hpow_ge1 (by positivity)
  have ht4 : (n : ℝ) ^ (c + 3) * (2 : ℝ) ^ ((48883 / 100000 : ℝ) * (n : ℝ)) ≤
      (n : ℝ) ^ (c + 3) * (2 : ℝ) ^ ((488845 / 1000000 : ℝ) * (n : ℝ)) :=
    mul_le_mul_of_nonneg_left (hpow_le _ (by norm_num)) (by positivity)
  have ht5 : (n : ℝ) ^ (c + 3) *
        (2 : ℝ) ^ (((48883 / 100000 : ℝ) + 20 * (1 / 100000000 : ℝ)) * (n : ℝ)) ≤
      (n : ℝ) ^ (c + 3) * (2 : ℝ) ^ ((488845 / 1000000 : ℝ) * (n : ℝ)) :=
    mul_le_mul_of_nonneg_left (hpow_le _ hexp.2.2.2.2.2.2.2.2.2.2.2.1.le) (by positivity)
  have htot : subsetSum0488Ops c n ≤
      17 * ((n : ℝ) ^ (c + 3) * (2 : ℝ) ^ ((488845 / 1000000 : ℝ) * (n : ℝ))) := by
    unfold subsetSum0488Ops
    linarith [ht1, ht2, ht3, ht4, ht5]
  calc
    subsetSum0488Ops c n
        ≤ 17 * ((n : ℝ) ^ (c + 3) * (2 : ℝ) ^ ((488845 / 1000000 : ℝ) * (n : ℝ))) := htot
    _ ≤ 17 * (C0 * (2 : ℝ) ^ ((48885 / 100000 : ℝ) * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left (hB0 n hn) (by norm_num)
    _ = 17 * C0 * (2 : ℝ) ^ ((48885 / 100000 : ℝ) * (n : ℝ)) := by ring

/-- Certified asymptotic runtime bound for `subsetProduct0488Ops` (including BSGS discrete logs):
`subsetProduct0488Ops c n <= C * 2^(0.48885 * n)` for all `n >= 1`. -/
theorem subsetProduct0488Ops_le (c : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      subsetProduct0488Ops c n ≤ C * (2 : ℝ) ^ ((48885 / 100000 : ℝ) * (n : ℝ)) := by
  have hexp := certB_exponents_certified
  obtain ⟨C0, hC0, hB0⟩ := poly_mul_rpow_le_const_mul_rpow (c + 3)
    (α := (488845 / 1000000 : ℝ)) (β := (48885 / 100000 : ℝ)) hexp.2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨32 * C0, by positivity, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnc_mono : ∀ k ≤ c + 3, (n : ℝ) ^ k ≤ (n : ℝ) ^ (c + 3) := fun k hk =>
    pow_le_pow_right₀ hn1 hk
  have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((488845 / 1000000 : ℝ) * (n : ℝ)) := by
    calc
      (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) := (Real.rpow_zero 2).symm
      _ ≤ (2 : ℝ) ^ ((488845 / 1000000 : ℝ) * (n : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by positivity)
  have hpow_le : ∀ α : ℝ, α ≤ 488845 / 1000000 →
      (2 : ℝ) ^ (α * (n : ℝ)) ≤ (2 : ℝ) ^ ((488845 / 1000000 : ℝ) * (n : ℝ)) := fun α hα =>
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg n))
  have ht1 : 12 * (n : ℝ) ^ 2 + 1 ≤
      13 * (n : ℝ) ^ (c + 3) * (2 : ℝ) ^ ((488845 / 1000000 : ℝ) * (n : ℝ)) := by
    have h1 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ (c + 3) := hnc_mono 2 (by omega)
    have h2 : (1 : ℝ) ≤ (n : ℝ) ^ (c + 3) := one_le_pow₀ hn1
    calc
      12 * (n : ℝ) ^ 2 + 1 ≤ 13 * (n : ℝ) ^ (c + 3) := by linarith
      _ = 13 * (n : ℝ) ^ (c + 3) * 1 := (mul_one _).symm
      _ ≤ 13 * (n : ℝ) ^ (c + 3) * (2 : ℝ) ^ ((488845 / 1000000 : ℝ) * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hpow_ge1 (by positivity)
  have ht2 : (n : ℝ) ^ (c + 2) * (2 : ℝ) ^ ((488840 / 1000000 : ℝ) * (n : ℝ)) ≤
      (n : ℝ) ^ (c + 3) * (2 : ℝ) ^ ((488845 / 1000000 : ℝ) * (n : ℝ)) :=
    mul_le_mul (hnc_mono (c + 2) (by omega)) (hpow_le _ hexp.2.1.2.2.le)
      (Real.rpow_nonneg (by norm_num) _) (by positivity)
  have ht3 : 4 * ((n : ℝ) + 1) * (2 : ℝ) ^ ((2588 / 10000 : ℝ) * (n : ℝ) + 1) ≤
      16 * (n : ℝ) ^ (c + 3) * (2 : ℝ) ^ ((488845 / 1000000 : ℝ) * (n : ℝ)) := by
    have hlin : (n : ℝ) + 1 ≤ 2 * (n : ℝ) ^ (c + 3) := by
      have h1 : (n : ℝ) ^ 1 ≤ (n : ℝ) ^ (c + 3) := hnc_mono 1 (by omega)
      have h2 : (1 : ℝ) ≤ (n : ℝ) ^ (c + 3) := one_le_pow₀ hn1
      simp only [pow_one] at h1
      linarith
    have hrp : (2 : ℝ) ^ ((2588 / 10000 : ℝ) * (n : ℝ) + 1) =
        2 * (2 : ℝ) ^ ((2588 / 10000 : ℝ) * (n : ℝ)) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one, mul_comm]
    rw [hrp]
    have hpow2 : (2 : ℝ) ^ ((2588 / 10000 : ℝ) * (n : ℝ)) ≤
        (2 : ℝ) ^ ((488845 / 1000000 : ℝ) * (n : ℝ)) := hpow_le _ (by norm_num)
    calc
      4 * ((n : ℝ) + 1) * (2 * (2 : ℝ) ^ ((2588 / 10000 : ℝ) * (n : ℝ)))
          = 8 * ((n : ℝ) + 1) * (2 : ℝ) ^ ((2588 / 10000 : ℝ) * (n : ℝ)) := by ring
      _ ≤ 8 * (2 * (n : ℝ) ^ (c + 3)) * (2 : ℝ) ^ ((488845 / 1000000 : ℝ) * (n : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hlin (by norm_num)) hpow2
              (Real.rpow_nonneg (by norm_num) _) (by positivity)
      _ = 16 * (n : ℝ) ^ (c + 3) * (2 : ℝ) ^ ((488845 / 1000000 : ℝ) * (n : ℝ)) := by ring
  have ht4 : (n : ℝ) ^ (c + 3) * (2 : ℝ) ^ ((48883 / 100000 : ℝ) * (n : ℝ)) ≤
      (n : ℝ) ^ (c + 3) * (2 : ℝ) ^ ((488845 / 1000000 : ℝ) * (n : ℝ)) :=
    mul_le_mul_of_nonneg_left (hpow_le _ (by norm_num)) (by positivity)
  have ht5 : (n : ℝ) ^ (c + 3) *
        (2 : ℝ) ^ (((48883 / 100000 : ℝ) + 20 * (1 / 100000000 : ℝ)) * (n : ℝ)) ≤
      (n : ℝ) ^ (c + 3) * (2 : ℝ) ^ ((488845 / 1000000 : ℝ) * (n : ℝ)) :=
    mul_le_mul_of_nonneg_left (hpow_le _ hexp.2.2.2.2.2.2.2.2.2.2.2.1.le) (by positivity)
  have htot : subsetProduct0488Ops c n ≤
      32 * ((n : ℝ) ^ (c + 3) * (2 : ℝ) ^ ((488845 / 1000000 : ℝ) * (n : ℝ))) := by
    unfold subsetProduct0488Ops
    linarith [ht1, ht2, ht3, ht4, ht5]
  calc
    subsetProduct0488Ops c n
        ≤ 32 * ((n : ℝ) ^ (c + 3) * (2 : ℝ) ^ ((488845 / 1000000 : ℝ) * (n : ℝ))) := htot
    _ ≤ 32 * (C0 * (2 : ℝ) ^ ((48885 / 100000 : ℝ) * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left (hB0 n hn) (by norm_num)
    _ = 32 * C0 * (2 : ℝ) ^ ((48885 / 100000 : ℝ) * (n : ℝ)) := by ring

/-- Certified asymptotic runtime bound for M3 Cert A (`beta = 1 / 2`, `0.48956 * n`):
`subsetSumCertAOps c n <= C * 2^(0.48956 * n)` for all `n >= 1`. -/
theorem subsetSumCertAOps_le (c : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      subsetSumCertAOps c n ≤ C * (2 : ℝ) ^ ((48956 / 100000 : ℝ) * (n : ℝ)) := by
  have hexp := certA_exponents_certified
  obtain ⟨C0, hC0, hB0⟩ := poly_mul_rpow_le_const_mul_rpow (c + 3)
    (α := (489555 / 1000000 : ℝ)) (β := (48956 / 100000 : ℝ)) hexp.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨17 * C0, by positivity, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnc_mono : ∀ k ≤ c + 3, (n : ℝ) ^ k ≤ (n : ℝ) ^ (c + 3) := fun k hk =>
    pow_le_pow_right₀ hn1 hk
  have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((489555 / 1000000 : ℝ) * (n : ℝ)) := by
    calc
      (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) := (Real.rpow_zero 2).symm
      _ ≤ (2 : ℝ) ^ ((489555 / 1000000 : ℝ) * (n : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by positivity)
  have hpow_le : ∀ α : ℝ, α ≤ 489555 / 1000000 →
      (2 : ℝ) ^ (α * (n : ℝ)) ≤ (2 : ℝ) ^ ((489555 / 1000000 : ℝ) * (n : ℝ)) := fun α hα =>
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg n))
  have ht1 : 12 * (n : ℝ) ^ 2 + 1 ≤
      13 * ((n : ℝ) ^ (c + 3) * (2 : ℝ) ^ ((489555 / 1000000 : ℝ) * (n : ℝ))) := by
    have h1 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ (c + 3) := hnc_mono 2 (by omega)
    have h2 : (1 : ℝ) ≤ (n : ℝ) ^ (c + 3) := one_le_pow₀ hn1
    calc
      12 * (n : ℝ) ^ 2 + 1 ≤ 13 * (n : ℝ) ^ (c + 3) := by linarith
      _ = 13 * ((n : ℝ) ^ (c + 3) * 1) := by ring
      _ ≤ 13 * ((n : ℝ) ^ (c + 3) * (2 : ℝ) ^ ((489555 / 1000000 : ℝ) * (n : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hpow_ge1 (by positivity)) (by norm_num)
  have ht2 : (n : ℝ) ^ (c + 2) * (2 : ℝ) ^ ((489550 / 1000000 : ℝ) * (n : ℝ)) ≤
      (n : ℝ) ^ (c + 3) * (2 : ℝ) ^ ((489555 / 1000000 : ℝ) * (n : ℝ)) :=
    mul_le_mul (hnc_mono (c + 2) (by omega)) (hpow_le _ hexp.2.1.2.2.le)
      (Real.rpow_nonneg (by norm_num) _) (by positivity)
  have ht3 : (n : ℝ) ^ (c + 2) ≤
      (n : ℝ) ^ (c + 3) * (2 : ℝ) ^ ((489555 / 1000000 : ℝ) * (n : ℝ)) := by
    calc
      (n : ℝ) ^ (c + 2) ≤ (n : ℝ) ^ (c + 3) := hnc_mono (c + 2) (by omega)
      _ = (n : ℝ) ^ (c + 3) * 1 := (mul_one _).symm
      _ ≤ (n : ℝ) ^ (c + 3) * (2 : ℝ) ^ ((489555 / 1000000 : ℝ) * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hpow_ge1 (by positivity)
  have ht4 : (n : ℝ) ^ (c + 3) * (2 : ℝ) ^ ((48954 / 100000 : ℝ) * (n : ℝ)) ≤
      (n : ℝ) ^ (c + 3) * (2 : ℝ) ^ ((489555 / 1000000 : ℝ) * (n : ℝ)) :=
    mul_le_mul_of_nonneg_left (hpow_le _ (by norm_num)) (by positivity)
  have ht5 : (n : ℝ) ^ (c + 3) *
        (2 : ℝ) ^ (((48954 / 100000 : ℝ) + 20 * (1 / 100000000 : ℝ)) * (n : ℝ)) ≤
      (n : ℝ) ^ (c + 3) * (2 : ℝ) ^ ((489555 / 1000000 : ℝ) * (n : ℝ)) :=
    mul_le_mul_of_nonneg_left (hpow_le _ hexp.2.2.2.2.2.2.2.2.2.2.1.le) (by positivity)
  have htot : subsetSumCertAOps c n ≤
      17 * ((n : ℝ) ^ (c + 3) * (2 : ℝ) ^ ((489555 / 1000000 : ℝ) * (n : ℝ))) := by
    unfold subsetSumCertAOps
    linarith [ht1, ht2, ht3, ht4, ht5]
  calc
    subsetSumCertAOps c n
        ≤ 17 * ((n : ℝ) ^ (c + 3) * (2 : ℝ) ^ ((489555 / 1000000 : ℝ) * (n : ℝ))) := htot
    _ ≤ 17 * (C0 * (2 : ℝ) ^ ((48956 / 100000 : ℝ) * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left (hB0 n hn) (by norm_num)
    _ = 17 * C0 * (2 : ℝ) ^ ((48956 / 100000 : ℝ) * (n : ℝ)) := by ring

/-! ### Part 3: The Three Flagship Headline Theorems (+ Cert A Corollary) -/

/-- **Flagship Theorem 1 (Component-Bundle Certification for Subset Sum at `0.48885 * n`):**
Formally certifies all mathematical components, analytic Boxcar-10 (`kappa = 1.0340`) finite-circle
quadrature bounds, Fourier inversion and alias-cancellation separation bounds, and explicit
five-phase operation-cost budget (`subsetSum0488Ops`) of the M3 Cert B Worst-Case Subset Sum
algorithm (strictly beating OpenAI `[138]`'s `0.49 * n` exponent). Scope note: this theorem is a
formal component-bundle certification of the mathematical theorems, quadrature certificates, and
closed-form phase-cost budget rather than an executable word-RAM or Turing-machine simulator.

For every bit-length polynomial degree `c : ℕ`:
1. **Certified Phase-Cost Budget:** `exists C > 0`, for all `n >= 1`,
   `subsetSum0488Ops c n <= C * 2^(0.48885 * n)`, with `0.48885 < 0.49`;
2. **MVV Isolation (`>= 11/12`):** For any `n >= 1`, `a : Fin n -> Nat`, and `t : Nat` with a
   nonempty solution family, uniform tie weights in `Fin (12 * n)` isolate a unique target with
   probability `>= 11/12`;
3. **Additive Prop 2.4 Dichotomy:** For any `n >= 1` and `w : Fin n -> Int`, either expected
   half-deficiency `<= (11175 / 1000000) * n` or random balanced splits satisfy both half-support
   bounds `<= 2^((1/2 - 11165/1000000) * n + 1/2)` with probability `>= 1 - 2 / ((1/100000)^2 * n)`;
4. **M3 Boxcar-10 Finite-Circle Lemma 3.2 (Cert B):** For all sufficiently large moduli `Q`, BOTH
   finite-circle filtering moments on `ZMod Q` are strictly `< 2^(51753 / 100000)` with nonnegative
   finite KL everywhere (supported by `certB_exponents_certified`);
5. **Exact Additive Fourier Inversion & Sharpened Lemma 5.2:** Exact Fourier inversion holds on
   `ZMod P` for every nonzero modulus `P`, and `additiveSparseDisc` obeys the sharpened `s0`-sparse
   prime-collision bound for all `2 * s0 <= n` and `L >= 14`;
6. **Exact Alias Cancellation Threshold Separation:** Whenever the checksum error satisfies
   `‖V_hat - V_rho‖ < 1/4`, the alias-cancelled statistic is `< 1/2` on empty bins and `> 1/2` on
   isolated bins (combining with `unconditioned_composition_five_sixths` for `<= 1/6` error). -/
theorem worstCase_subsetSum_048885 (c : ℕ) :
    (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      subsetSum0488Ops c n ≤ C * (2 : ℝ) ^ ((48885 / 100000 : ℝ) * (n : ℝ))) ∧
    ((48885 / 100000 : ℝ) < 49 / 100) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ (a : Fin n → ℕ) (t : ℕ),
      (Finset.univ.filter fun x : Fin n → Bool => ∑ i ∈ boolEquivFinset n x, a i = t).Nonempty →
      (11 : ℝ) / 12 ≤
        ((Finset.univ.filter (hasUniqueMin (@valPos (12 * n))
          (Finset.univ.filter fun x : Fin n → Bool =>
            ∑ i ∈ boolEquivFinset n x, a i = t))).card : ℝ) / ((12 * n : ℕ) : ℝ) ^ n) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ (w : Fin n → ℤ),
      permMean (fun σ => additiveDeficiency w (permPrefix (n / 2) σ)) ≤
        (11175 / 1000000 : ℝ) * (n : ℝ) ∨
      (1 - 2 / (((11175 / 1000000 : ℝ) - 11165 / 1000000) ^ 2 * (n : ℝ)) ≤
        ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
          ((additiveSupport w (permPrefix (n / 2) σ)).card : ℝ) ≤
            (2 : ℝ) ^ (((1 : ℝ) / 2 - 11165 / 1000000) * (n : ℝ) + (1 : ℝ) / 2) ∧
          ((additiveSupport w (permPrefix (n / 2) σ)ᶜ).card : ℝ) ≤
            (2 : ℝ) ^ (((1 : ℝ) / 2 - 11165 / 1000000) * (n : ℝ) + (1 : ℝ) / 2)).card : ℝ) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ))) ∧
    (∃ Q₀ : ℕ, 0 < Q₀ ∧ ∀ Q : ℕ, Q₀ ≤ Q → ∀ [NeZero Q],
      (∑ x : ZMod Q, boxcarM2 (angQ Q x) *
        (2 : ℝ) ^ ((834 / 100 : ℝ) * ((2876 / 100000 : ℝ) - finU Q x))) / (Q : ℝ) <
        (2 : ℝ) ^ (51753 / 100000 : ℝ) ∧
      (∑ x : ZMod Q, boxcarM2 (angQ Q x) *
        (2 : ℝ) ^ ((814 / 100 : ℝ) * ((2876 / 46007 : ℝ) * finV Q x - finU Q x))) / (Q : ℝ) <
        (2 : ℝ) ^ (51753 / 100000 : ℝ) ∧
      (∀ x : ZMod Q, 0 ≤ finD Q x ∧ 0 ≤ finD Q x - finA Q x ∧
        0 ≤ finD Q x - finE Q x ∧ 0 ≤ finV Q x)) ∧
    (∀ (n P : ℕ) [NeZero P] (b : Fin n → ZMod P) (φ : Fin n → ZMod P) (ρ : ZMod P),
      (P : ℂ) * binChecksum b φ ρ = ∑ k : ZMod P, fourierIntegrand (fourierZMod P) b φ ρ k) ∧
    (∀ (n s0 B L : ℕ), 0 < n → 2 * s0 ≤ n → 14 ≤ L → ∀ (w : Fin n → ℤ),
      (∀ v ∈ sparsePairs n s0, additiveSparseDisc w v ≠ 0 →
        (additiveSparseDisc w v).natAbs < 2 ^ B) →
      (((primesInDyadic L).filter (fun p : ℕ =>
          ∃ v ∈ sparsePairs n s0, additiveSparseDisc w v ≠ 0 ∧
            (p : ℤ) ∣ additiveSparseDisc w v)).card : ℝ) / ((primesInDyadic L).card : ℝ) ≤
        ((s0 : ℝ) + 1) *
          (2 : ℝ) ^ ((binEntropy2 ((s0 : ℝ) / (n : ℝ)) + (s0 : ℝ) / (n : ℝ)) * (n : ℝ)) *
          ((6 : ℝ) * (B : ℝ) * (L : ℝ) / (2 : ℝ) ^ L)) ∧
    (∀ (n P : ℕ) [NeZero P] (b : Fin n → ZMod P) (φ : Fin n → ZMod P) (ρ : ZMod P) (V_hat : ℂ),
      ‖V_hat - binChecksum b φ ρ‖ < 1 / 4 →
      ‖V_hat - ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin n) => (∑ i ∈ I, b i) = ρ),
          subsetPhaseChar φ I‖ < 1 / 2 ∧
      ∀ I_star : Finset (Fin n), ∑ i ∈ I_star, b i = ρ →
        1 / 2 < ‖V_hat -
          ∑ I ∈ (Finset.univ.filter (fun I : Finset (Fin n) => (∑ i ∈ I, b i) = ρ)) \ {I_star},
            subsetPhaseChar φ I‖) := by
  refine ⟨subsetSum0488Ops_le c, by norm_num, ?_, ?_,
    boxcar10_finite_circle_lemma_3_2_certB, ?_, ?_, ?_⟩
  · intro n hn a t hne
    exact mvv_isolation_prob_twelve_n (by omega) le_rfl valPos_injective hne
  · intro n hn w
    exact subsetSum_prelim_dichotomy hn w (by norm_num)
  · intro n P _ b φ ρ
    simpa [ZMod.card] using fourier_inversion_checksum (fourierZMod P) b φ ρ
  · intro n s0 B L hn h2s hL w hB
    exact sharpened_lemma_5_2 hn h2s hL (additiveSparseDisc w) hB
  · intro n P _ b φ ρ V_hat herr
    exact ⟨empty_bin_decision_below_half b φ ρ V_hat herr,
      fun I_star hI => isolated_bin_decision_above_half b φ ρ I_star hI V_hat herr⟩

/-- **Flagship Theorem 2 (Component-Bundle Certification for Worst-Case Exact Subset Product at
`0.48885 * n` Without Integer Factoring):**
Formally certifies all mathematical components, analytic Boxcar-10 composite-modulus finite-circle
quadrature bounds, the complete rational-cleared discrete-log-to-discrepancy bridge (with zero
factoring of `a_i` or `t`), product-group Fourier inversion, alias-cancellation separation, and
explicit five-phase operation-cost budget (`subsetProduct0488Ops`) for the M3 Cert B Worst-Case
Exact Subset Product algorithm (`prod_{i in I} a_i = t`, `a_i > 0`, `b <= n^c`). Scope note: this
theorem is a formal component-bundle certification of the mathematical theorems, quadrature
certificates, and closed-form phase-cost budget rather than an executable word-RAM or
Turing-machine simulator.

For every bit-length polynomial degree `c : ℕ`:
1. **Certified Phase-Cost Budget (including BSGS term):** `exists C > 0`, for all `n >= 1`,
   `subsetProduct0488Ops c n <= C * 2^(0.48885 * n)`, with `0.48885 < 1 / 2`, and BSGS cost
   expression `2 * (n + 1) * (Nat.sqrt P + 1) <= 4 * (n + 1) * 2^((2588/10000) * n + 1)` whenever
   `P <= 2^((51759/100000) * n + 1)`;
2. **MVV Isolation (`>= 11/12`):** Uniform tie weights in `Fin (12 * n)` isolate a unique Subset
   Product solution with probability `>= 11/12`;
3. **Multiplicative Prop 2.4 Dichotomy:** Unified abelian-monoid deficiency on `(Nat, *)` gives
   either expected half-deficiency `<= (11175 / 1000000) * n` or balanced half-supports
   `<= 2^((1/2 - 11165/1000000) * n + 1/2)` with probability `>= 1 - 2 / ((1/100000)^2 * n)`;
4. **Rational-Cleared Exactness, Discrete-Log Exclusion & Prime Collision (ZERO Factoring):**
   - `multDiscrepancy_eq_zero_iff_symmDiff`: for `a_i > 0`, `multDiscrepancy a t F 1_J = 0` iff
     `prod_{i in symmDiff J F} a_i = t`;
   - `multDiscrepancy_dvd_of_dlog_eq`: every flipped discrete-log congruence mod `P - 1` forces
     `P | multDiscrepancy a t F mu` (without factoring `a_i` or `t`);
   - `multDiscrepancy_prime_collision_bound`: nonzero discrepancies hit at most a
     `6 * (2*n + 1) * b * L / 2^L` fraction of primes in `[2^L, 2^(L+1))`;
5. **Composite-Modulus Boxcar-10 Lemma 3.2 + Product-Group Fourier Inversion:** For all sufficiently
   large moduli `Q` (prime or composite, including `Q = (P - 1) * N1`), BOTH finite-circle moments
   are `< 2^(51753 / 100000)`, exact Fourier inversion holds on `ZMod M1 x ZMod M2`, and
   `multSparseDisc` satisfies M3's sharpened Lemma 5.2;
6. **Exact Alias Cancellation Threshold Separation on `ZMod M1 x ZMod M2`:** Whenever
   `‖V_hat - V_rho‖ < 1/4`, the alias-cancelled statistic is `< 1/2` on empty bins and `> 1/2` on
   isolated bins. -/
theorem worstCase_subsetProduct_048885_noFactoring (c : ℕ) :
    (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      subsetProduct0488Ops c n ≤ C * (2 : ℝ) ^ ((48885 / 100000 : ℝ) * (n : ℝ))) ∧
    ((48885 / 100000 : ℝ) < 1 / 2) ∧
    (∀ (n P : ℕ), (P : ℝ) ≤ (2 : ℝ) ^ ((51759 / 100000 : ℝ) * (n : ℝ) + 1) →
      (2 * (n + 1) * (Nat.sqrt P + 1) : ℝ) ≤
        4 * ((n : ℝ) + 1) * (2 : ℝ) ^ ((2588 / 10000 : ℝ) * (n : ℝ) + 1)) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ (a : Fin n → ℕ) (t : ℕ),
      (Finset.univ.filter fun x : Fin n → Bool => ∏ i ∈ boolEquivFinset n x, a i = t).Nonempty →
      (11 : ℝ) / 12 ≤
        ((Finset.univ.filter (hasUniqueMin (@valPos (12 * n))
          (Finset.univ.filter fun x : Fin n → Bool =>
            ∏ i ∈ boolEquivFinset n x, a i = t))).card : ℝ) / ((12 * n : ℕ) : ℝ) ^ n) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ (a : Fin n → ℕ),
      permMean (fun σ => multiplicativeDeficiency a (permPrefix (n / 2) σ)) ≤
        (11175 / 1000000 : ℝ) * (n : ℝ) ∨
      (1 - 2 / (((11175 / 1000000 : ℝ) - 11165 / 1000000) ^ 2 * (n : ℝ)) ≤
        ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
          ((multiplicativeSupport a (permPrefix (n / 2) σ)).card : ℝ) ≤
            (2 : ℝ) ^ (((1 : ℝ) / 2 - 11165 / 1000000) * (n : ℝ) + (1 : ℝ) / 2) ∧
          ((multiplicativeSupport a (permPrefix (n / 2) σ)ᶜ).card : ℝ) ≤
            (2 : ℝ) ^ (((1 : ℝ) / 2 - 11165 / 1000000) * (n : ℝ) + (1 : ℝ) / 2)).card : ℝ) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ))) ∧
    (∀ (n : ℕ) (a : Fin n → ℕ), (∀ i, 0 < a i) → ∀ (t : ℕ) (F J : Finset (Fin n)),
      multDiscrepancy a t F (fun i => if i ∈ J then 1 else 0) = 0 ↔
        ∏ i ∈ symmDiff J F, a i = t) ∧
    (∀ (n P : ℕ) [Fact P.Prime] (a : Fin n → ℕ) (t : ℕ) (F : Finset (Fin n)) (μ : Fin n → ℕ),
      (∀ i, μ i ≤ 2) → ∀ (g : ZMod P), g ≠ 0 → ∀ (dlog : Fin n → ℕ) (rho : ℕ),
      (∀ i, g ^ dlog i = (a i : ZMod P)) →
      g ^ rho = (t : ZMod P) →
      (∑ i : Fin n, (if i ∈ F then -(μ i : ℤ) else (μ i : ℤ)) * (dlog i : ℤ)) ≡
        (rho : ℤ) - ∑ i ∈ F, (dlog i : ℤ) [ZMOD ((P - 1 : ℕ) : ℤ)] →
      (P : ℤ) ∣ multDiscrepancy a t F μ) ∧
    (∀ (L n b : ℕ), 14 ≤ L → 1 ≤ b → ∀ (a : Fin n → ℕ) (t : ℕ),
      (∀ i, a i < 2 ^ b) → t < 2 ^ b → ∀ (F : Finset (Fin n)) (μ : Fin n → ℕ),
      (∀ i, μ i ≤ 2) → multDiscrepancy a t F μ ≠ 0 →
      (((primesInDyadic L).filter fun p : ℕ => (p : ℤ) ∣ multDiscrepancy a t F μ).card : ℝ) /
          ((primesInDyadic L).card : ℝ) ≤
        6 * (((2 * n + 1) * b : ℕ) : ℝ) * (L : ℝ) / (2 : ℝ) ^ L) ∧
    (∃ Q₀ : ℕ, 0 < Q₀ ∧ ∀ Q : ℕ, Q₀ ≤ Q → ∀ [NeZero Q],
      (∑ x : ZMod Q, boxcarM2 (angQ Q x) *
        (2 : ℝ) ^ ((834 / 100 : ℝ) * ((2876 / 100000 : ℝ) - finU Q x))) / (Q : ℝ) <
        (2 : ℝ) ^ (51753 / 100000 : ℝ) ∧
      (∑ x : ZMod Q, boxcarM2 (angQ Q x) *
        (2 : ℝ) ^ ((814 / 100 : ℝ) * ((2876 / 46007 : ℝ) * finV Q x - finU Q x))) / (Q : ℝ) <
        (2 : ℝ) ^ (51753 / 100000 : ℝ) ∧
      (∀ x : ZMod Q, 0 ≤ finD Q x ∧ 0 ≤ finD Q x - finA Q x ∧
        0 ≤ finD Q x - finE Q x ∧ 0 ≤ finV Q x)) ∧
    (∀ (n M₁ M₂ : ℕ) [NeZero M₁] [NeZero M₂]
      (b : Fin n → ZMod M₁ × ZMod M₂) (φ : Fin n → ZMod (M₁ * M₂)) (ρ : ZMod M₁ × ZMod M₂),
      ((M₁ * M₂ : ℕ) : ℂ) * binChecksum b φ ρ =
        ∑ k : ZMod M₁ × ZMod M₂, fourierIntegrand (fourierZModProd M₁ M₂) b φ ρ k) ∧
    (∀ (n s0 B L : ℕ), 0 < n → 2 * s0 ≤ n → 14 ≤ L → ∀ (a : Fin n → ℕ),
      (∀ v ∈ sparsePairs n s0, multSparseDisc a v ≠ 0 →
        (multSparseDisc a v).natAbs < 2 ^ B) →
      (((primesInDyadic L).filter (fun p : ℕ =>
          ∃ v ∈ sparsePairs n s0, multSparseDisc a v ≠ 0 ∧
            (p : ℤ) ∣ multSparseDisc a v)).card : ℝ) / ((primesInDyadic L).card : ℝ) ≤
        ((s0 : ℝ) + 1) *
          (2 : ℝ) ^ ((binEntropy2 ((s0 : ℝ) / (n : ℝ)) + (s0 : ℝ) / (n : ℝ)) * (n : ℝ)) *
          ((6 : ℝ) * (B : ℝ) * (L : ℝ) / (2 : ℝ) ^ L)) ∧
    (∀ (n M₁ M₂ : ℕ) [NeZero M₁] [NeZero M₂]
      (b : Fin n → ZMod M₁ × ZMod M₂) (φ : Fin n → ZMod (M₁ * M₂))
      (ρ : ZMod M₁ × ZMod M₂) (V_hat : ℂ),
      ‖V_hat - binChecksum b φ ρ‖ < 1 / 4 →
      ‖V_hat - ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin n) => (∑ i ∈ I, b i) = ρ),
          subsetPhaseChar φ I‖ < 1 / 2 ∧
      ∀ I_star : Finset (Fin n), ∑ i ∈ I_star, b i = ρ →
        1 / 2 < ‖V_hat -
          ∑ I ∈ (Finset.univ.filter (fun I : Finset (Fin n) => (∑ i ∈ I, b i) = ρ)) \ {I_star},
            subsetPhaseChar φ I‖) := by
  refine ⟨subsetProduct0488Ops_le c, by norm_num, fun _ _ hP => bsgs_dlog_cost_bound hP,
    ?_, ?_, ?_, ?_, ?_, boxcar10_finite_circle_lemma_3_2_certB, ?_, ?_, ?_⟩
  · intro n hn a t hne
    exact mvv_isolation_prob_twelve_n (by omega) le_rfl valPos_injective hne
  · intro n hn a
    exact subsetProduct_prelim_dichotomy hn a (by norm_num)
  · intro n a hapos t F J
    exact multDiscrepancy_eq_zero_iff_symmDiff hapos t F J
  · intro n P _ a t F μ hμ g hg dlog rho hdlog hrho hcong
    exact multDiscrepancy_dvd_of_dlog_eq a t F hμ g hg dlog rho hdlog hrho hcong
  · intro L n b hL hb a t ha ht F μ hμ hD
    exact multDiscrepancy_prime_collision_bound hL hb ha ht F hμ hD
  · intro n M₁ M₂ _ _ b φ ρ
    have : NeZero (M₁ * M₂) := ⟨mul_ne_zero (NeZero.ne M₁) (NeZero.ne M₂)⟩
    simpa [Fintype.card_prod, ZMod.card, Nat.cast_mul] using
      fourier_inversion_checksum (fourierZModProd M₁ M₂) b φ ρ
  · intro n s0 B L hn h2s hL a hB
    exact sharpened_lemma_5_2 hn h2s hL (multSparseDisc a) hB
  · intro n M₁ M₂ _ _ b φ ρ V_hat herr
    exact ⟨empty_bin_decision_below_half b φ ρ V_hat herr,
      fun I_star hI => isolated_bin_decision_above_half b φ ρ I_star hI V_hat herr⟩

/-- **Cert A Corollary (Component-Bundle Certification for `beta = 1/2` at `0.48956 * n`):**
Formally certifies the five-phase cost budget (`subsetSumCertAOps c n <= C * 2^(0.48956 * n)`
with `0.48956 < 0.49`) and the kernel-verified Boxcar-10 (`kappa = 1.0340`) finite-circle Lemma 3.2
quadrature bounds for M3 Cert A (without modifying OpenAI `[138]`'s `beta = 1/2` alias extractor).
Scope note: certifies the analytic quadrature bounds and phase-cost budget rather than a word-RAM
simulator. -/
theorem worstCase_subsetSum_certA_048956 (c : ℕ) :
    (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      subsetSumCertAOps c n ≤ C * (2 : ℝ) ^ ((48956 / 100000 : ℝ) * (n : ℝ))) ∧
    ((48956 / 100000 : ℝ) < 49 / 100) ∧
    (∃ Q₀ : ℕ, 0 < Q₀ ∧ ∀ Q : ℕ, Q₀ ≤ Q → ∀ [NeZero Q],
      (∑ x : ZMod Q, boxcarM2 (angQ Q x) *
        (2 : ℝ) ^ ((833 / 100 : ℝ) * ((2886 / 100000 : ℝ) - finU Q x))) / (Q : ℝ) <
        (2 : ℝ) ^ (51833 / 100000 : ℝ) ∧
      (∑ x : ZMod Q, boxcarM2 (angQ Q x) *
        (2 : ℝ) ^ ((814 / 100 : ℝ) * ((481 / 7678 : ℝ) * finV Q x - finU Q x))) / (Q : ℝ) <
        (2 : ℝ) ^ (51833 / 100000 : ℝ) ∧
      (∀ x : ZMod Q, 0 ≤ finD Q x ∧ 0 ≤ finD Q x - finA Q x ∧
        0 ≤ finD Q x - finE Q x ∧ 0 ≤ finV Q x)) :=
  ⟨subsetSumCertAOps_le c, by norm_num, boxcar10_finite_circle_lemma_3_2_certA⟩

/-- **Flagship Theorem 3 (Direct 2-Way LSF Instantiation of `explicit_alias_sanov_barrier`):**
For ALL `0 < tau <= 0.4798`, ALL `eta >= 1 - tau`, ALL `c >= 0`, and EVERY continuous positive
2-way LSF filtering scheme `(f_*, g_*, K)` on the circle (with `f_*` `2*pi`-periodic,
`circleAvgReal f_* = circleAvgReal g_* = circleAvgReal (K x) = 1`, and continuous gain function),
the first filtering moment STRICTLY exceeds `1 - tau`:
  `1 - tau < log_2(circleAvgReal (fun x => (2 + 2 cos x) *`
  `2^(c * ((eta - tau) - twoWayLSFGain f_* g_* K x))))`. -/
theorem explicit_alias_sanov_barrier_twoWayLSF {tau eta c : ℝ}
    (htau_pos : 0 < tau) (htau_le : tau ≤ 4798 / 10000)
    (heta : 1 - tau ≤ eta) (hc : 0 ≤ c)
    (fStar gStar : ℝ → ℝ) (K : ℝ → ℝ → ℝ)
    (hf_cont : Continuous fStar) (hg_cont : Continuous gStar)
    (hf_per : Function.Periodic fStar (2 * Real.pi))
    (hf_pos : ∀ x, 0 < fStar x) (hg_pos : ∀ w, 0 < gStar w)
    (hf_avg : circleAvgReal fStar = 1) (hg_avg : circleAvgReal gStar = 1)
    (hK_cont : ∀ x, Continuous (K x))
    (hK_pos : ∀ x w, 0 < K x w) (hK_avg : ∀ x, circleAvgReal (K x) = 1)
    (hgain_cont : Continuous (twoWayLSFGain fStar gStar K)) :
    1 - tau < Real.logb 2 (circleAvgReal (fun x =>
      boxcarM2 x * (2 : ℝ) ^ (c * ((eta - tau) - twoWayLSFGain fStar gStar K x)))) := by
  have hbar := (explicit_alias_sanov_barrier htau_pos htau_le heta hc).2
    (twoWayLSFGain fStar gStar K) hgain_cont
  exact hbar fun p hp hpu =>
    two_way_lsf_sanov_bound hf_cont hg_cont hf_per hf_pos hg_pos hf_avg hg_avg
      hK_cont hK_pos hK_avg hp hpu

end Papers.subset_sum_product_0488
