module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.ZMod.Basic
public import Papers.subset_sum_product_0488.BoxcarBlocks
public import Papers.subset_sum_product_0488.BoxcarFiniteCircle
public import Papers.subset_sum_product_0488.ChecksumEstimator
public import Papers.subset_sum_product_0488.ChecksumFilter
public import Papers.subset_sum_product_0488.FiniteProbSpace

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Phase 5B: Fourier Checksum Algorithm Definition, Hard Work Cutoff & Expected Work Bound

Defines the concrete Phase 5 Fourier checksum estimator (`checksumAlg`), its honest operation
counter (`chkRawWork`, `checksumWork`), and its deterministic hard work-budget cutoff
(`chkWorkCap n N_tgt`), and proves:
- `chkWorkCap_le_exp`: `chkWorkCap n N_tgt <= C * 2^((48884/100000) * n)` for all
  `N_tgt <= 12 * n^2 + 1`;
- `expected_chkMatchSet_coins_le`: expected match-set size over `ChkCoins Q n`;
- `expected_chkRawWork_le`: expected raw Phase 5 work is at most `chkWorkExpBound n N_tgt`.
-/

public section

namespace Papers.subset_sum_product_0488

open scoped BigOperators

section WorkAnalysis

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
variable {Q n : ℕ} [NeZero Q]

private local instance instNonemptyChkSamp (n : ℕ) :
    Nonempty (Fin (chkNumSamples n) → Fin (Nat.factorial (chkMaxMatchBound n))) :=
  ⟨fun _ => ⟨0, Nat.factorial_pos _⟩⟩

/-! ### Part 1: Pattern Estimator, Honest Work Counter & Hard Cutoff -/

/-- Pattern-`π` filtered Fourier integrand `J_π(k) = if patternOf(x(k)) = π then J_ρ(k) else 0`. -/
noncomputable def chkPatIntegrand (GS : GroupSplit G Q) (b : Fin n → G) (φ : Fin n → ZMod Q)
    (ρ : G) (π : ChkPat) (k : G) : ℂ :=
  letI := Classical.propDecidable (patternOf (shiftedAngle GS.FG b φ k) = π)
  if patternOf (shiftedAngle GS.FG b φ k) = π then fourierIntegrand GS.FG b φ ρ k else 0

lemma chkPatIntegrand_def (GS : GroupSplit G Q) (b : Fin n → G) (φ : Fin n → ZMod Q)
    (ρ : G) (π : ChkPat) (k : G) :
    chkPatIntegrand GS b φ ρ π k =
      (letI := Classical.propDecidable (patternOf (shiftedAngle GS.FG b φ k) = π)
       if patternOf (shiftedAngle GS.FG b φ k) = π then
         fourierIntegrand GS.FG b φ ρ k else 0) := by rfl

/-- Concrete pattern-`π` estimator for target `ρ`:
exact enumeration in the exact regime (`chkIsExact n π`), and `chkNumSamples n` i.i.d. uniform
inverse-multiplicity draws from `chkMatchSet` otherwise. -/
noncomputable def chkPatternEst (GS : GroupSplit G Q) (b : Fin n → G) (ρ : G) (π : ChkPat)
    (ω : ChkCoins Q n) : ℂ :=
  let φ := ω.1
  let θ := ω.2.1
  let samp := ω.2.2
  let M := chkMatchSet GS b φ θ π
  let mu := chkMu GS b φ θ π
  let J := chkPatIntegrand GS b φ ρ π
  if hpos : 0 < M.card then
    letI := Classical.propDecidable (chkIsExact n π)
    if chkIsExact n π then
      (∑ m ∈ M, invMultSample (chkComb GS π) J mu M.card m) / (M.card : ℂ)
    else
      let eM : Fin M.card ≃ {m // m ∈ M} :=
        (Fintype.equivFinOfCardEq (Fintype.card_coe M)).symm
      (∑ j : Fin (chkNumSamples n),
        invMultSample (chkComb GS π) J mu M.card
          (eM ⟨(samp j).val % M.card, Nat.mod_lt _ hpos⟩).1) / (chkNumSamples n : ℂ)
  else
    0

lemma chkPatternEst_def (GS : GroupSplit G Q) (b : Fin n → G) (ρ : G) (π : ChkPat)
    (ω : ChkCoins Q n) :
    chkPatternEst GS b ρ π ω =
      (let φ := ω.1
       let θ := ω.2.1
       let samp := ω.2.2
       let M := chkMatchSet GS b φ θ π
       let mu := chkMu GS b φ θ π
       let J := chkPatIntegrand GS b φ ρ π
       if hpos : 0 < M.card then
         letI := Classical.propDecidable (chkIsExact n π)
         if chkIsExact n π then
           (∑ m ∈ M, invMultSample (chkComb GS π) J mu M.card m) / (M.card : ℂ)
         else
           let eM : Fin M.card ≃ {m // m ∈ M} :=
             (Fintype.equivFinOfCardEq (Fintype.card_coe M)).symm
           (∑ j : Fin (chkNumSamples n),
             invMultSample (chkComb GS π) J mu M.card
               (eM ⟨(samp j).val % M.card, Nat.mod_lt _ hpos⟩).1) / (chkNumSamples n : ℂ)
       else 0) := by rfl

/-- Honest Phase 5 raw operation count for a single pattern `π`. -/
noncomputable def chkPatRawWork (GS : GroupSplit G Q) (b : Fin n → G) (N_tgt : ℕ)
    (π : ChkPat) (ω : ChkCoins Q n) : ℝ :=
  letI := GS.instFintypeH (chkSplitS n π)
  letI := GS.instFintypeL (chkSplitS n π)
  letI := Classical.propDecidable (chkIsExact n π)
  let mSum : ℝ := ∑ r ∈ chkActiveBlocks n π, (chkBlockShifts n π r : ℝ)
  let scanCost : ℝ :=
    ((Fintype.card (GS.splitH (chkSplitS n π)) : ℝ) +
     (Fintype.card (GS.splitL (chkSplitS n π)) : ℝ)) * mSum * ((n : ℝ) + 1)
  let listCost : ℝ :=
    (∑ ν : ChkBkt n π, ((chkListA GS b ω.1 ω.2.1 π ν).card : ℝ)) +
    (∑ ν : ChkBkt n π, ((chkListB GS b ω.2.1 π ν).card : ℝ))
  let evalCost : ℝ :=
    (if chkIsExact n π then ((chkMatchSet GS b ω.1 ω.2.1 π).card : ℝ)
      else (chkNumSamples n : ℝ)) * ((n : ℝ) + (N_tgt : ℝ) + mSum + 1)
  scanCost + listCost + evalCost

/-- Honest Phase 5 raw operation count across all patterns `π : ChkPat` and `N_tgt` targets. -/
noncomputable def chkRawWork (GS : GroupSplit G Q) (b : Fin n → G) (N_tgt : ℕ)
    (ω : ChkCoins Q n) : ℝ :=
  ∑ π : ChkPat, chkPatRawWork GS b N_tgt π ω

lemma chkRawWork_nonneg (GS : GroupSplit G Q) (b : Fin n → G) (N_tgt : ℕ) (ω : ChkCoins Q n) :
    0 ≤ chkRawWork GS b N_tgt ω := by
  unfold chkRawWork chkPatRawWork
  refine Finset.sum_nonneg fun π _ => ?_
  dsimp only
  have h1 : 0 ≤ ∑ r ∈ chkActiveBlocks n π, (chkBlockShifts n π r : ℝ) :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have h2 : 0 ≤ (∑ ν : ChkBkt n π, ((chkListA GS b ω.1 ω.2.1 π ν).card : ℝ)) +
      (∑ ν : ChkBkt n π, ((chkListB GS b ω.2.1 π ν).card : ℝ)) :=
    add_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
      (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
  have h3 : 0 ≤ (letI := Classical.propDecidable (chkIsExact n π)
      if chkIsExact n π then ((chkMatchSet GS b ω.1 ω.2.1 π).card : ℝ)
      else (chkNumSamples n : ℝ)) := by split_ifs <;> positivity
  exact add_nonneg (add_nonneg (by positivity) h2) (mul_nonneg h3 (by positivity))

/-- Deterministic Phase 5 expected-work upper bound (pure function of `n` and `N_tgt`). -/
noncomputable def chkWorkExpBound (n N_tgt : ℕ) : ℝ :=
  (Fintype.card ChkPat : ℝ) *
    ((64 * (chkBBlk : ℝ) * (12 * (n : ℝ) ^ 2 + 1) * ((n : ℝ) + 1) ^ 2 +
      (8 * ((n : ℝ) + 1)) ^ chkBBlk * (12 * (n : ℝ) ^ 2 + 20) +
      (8 * ((n : ℝ) + 1)) ^ (chkBBlk + 1) * (12 * (n : ℝ) ^ 2 + 20) *
        ((n : ℝ) + (N_tgt : ℝ) + (chkBBlk : ℝ) + 2)) *
      (2 : ℝ) ^ ((certBTau + 2 / 1000000 : ℝ) * (n : ℝ) + 200))

/-- Deterministic Phase 5 hard work-budget cutoff (`96 * chkWorkExpBound n N_tgt`). -/
noncomputable def chkWorkCap (n N_tgt : ℕ) : ℝ :=
  96 * chkWorkExpBound n N_tgt

lemma chkWorkCap_def (n N_tgt : ℕ) : chkWorkCap n N_tgt = 96 * chkWorkExpBound n N_tgt := by rfl

lemma chkWorkCap_pos (n N_tgt : ℕ) : 0 < chkWorkCap n N_tgt := by
  unfold chkWorkCap chkWorkExpBound
  have hpat : (0 : ℝ) < (Fintype.card ChkPat : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hB : (0 : ℝ) < (chkBBlk : ℝ) := Nat.cast_pos.mpr chkBBlk_pos
  positivity

/-- Concrete Phase 5 Fourier checksum algorithm with deterministic hard work-budget cutoff:
returns `(aborted, V_hat)` where `aborted = true` iff `chkRawWork > chkWorkCap n N_tgt`.
Never inspects any exact solution. -/
noncomputable def checksumAlg (GS : GroupSplit G Q) (b : Fin n → G) {N_tgt : ℕ}
    (ρ : Fin N_tgt → G) (ω : ChkCoins Q n) : Bool × (Fin N_tgt → ℂ) :=
  letI := Classical.propDecidable (chkRawWork GS b N_tgt ω ≤ chkWorkCap n N_tgt)
  if chkRawWork GS b N_tgt ω ≤ chkWorkCap n N_tgt then
    (false, fun s => ∑ π : ChkPat, chkPatternEst GS b (ρ s) π ω)
  else
    (true, fun _ => 0)

lemma checksumAlg_of_le (GS : GroupSplit G Q) (b : Fin n → G) {N_tgt : ℕ}
    (ρ : Fin N_tgt → G) (ω : ChkCoins Q n)
    (hle : chkRawWork GS b N_tgt ω ≤ chkWorkCap n N_tgt) :
    checksumAlg GS b ρ ω = (false, fun s => ∑ π : ChkPat, chkPatternEst GS b (ρ s) π ω) := by
  unfold checksumAlg; simp [hle]

/-- Every-execution Phase 5 work counter capped at `chkWorkCap n N_tgt`. -/
noncomputable def checksumWork (GS : GroupSplit G Q) (b : Fin n → G) (N_tgt : ℕ)
    (ω : ChkCoins Q n) : ℝ :=
  min (chkRawWork GS b N_tgt ω) (chkWorkCap n N_tgt)

lemma checksumWork_nonneg (GS : GroupSplit G Q) (b : Fin n → G) (N_tgt : ℕ) (ω : ChkCoins Q n) :
    0 ≤ checksumWork GS b N_tgt ω :=
  le_min (chkRawWork_nonneg GS b N_tgt ω) (chkWorkCap_pos n N_tgt).le

lemma checksumWork_le_cap (GS : GroupSplit G Q) (b : Fin n → G) (N_tgt : ℕ) (ω : ChkCoins Q n) :
    checksumWork GS b N_tgt ω ≤ chkWorkCap n N_tgt :=
  min_le_right _ _

/-- Deterministic work-cap asymptotic bound: for `N_tgt <= 12 * n^2 + 1`,
`chkWorkCap n N_tgt <= C * 2 ^ ((48884 / 100000) * n)` for all `n`. -/
theorem chkWorkCap_le_exp :
    ∃ C : ℝ, 0 < C ∧ ∀ n N_tgt : ℕ, N_tgt ≤ 12 * n ^ 2 + 1 →
      chkWorkCap n N_tgt ≤ C * (2 : ℝ) ^ ((48884 / 100000 : ℝ) * (n : ℝ)) := by
  have hmargin : (0 : ℝ) < (48884 / 100000 : ℝ) - (certBTau + 2 / 1000000) := by
    rw [certBTau_eq]; norm_num
  obtain ⟨Cp, hCp, hpow⟩ := pow_le_const_mul_two_rpow (chkBBlk + 5) hmargin
  let K0 : ℝ := 96 * (Fintype.card ChkPat : ℝ) *
    (64 * (chkBBlk : ℝ) * 13 + 8 ^ chkBBlk * 32 +
      8 ^ (chkBBlk + 1) * 32 * (14 + (chkBBlk : ℝ) + 2)) * (2 : ℝ) ^ (200 : ℝ)
  have hK0 : 0 < K0 := by
    dsimp only [K0]
    have hpat : (0 : ℝ) < (Fintype.card ChkPat : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hB : (0 : ℝ) < (chkBBlk : ℝ) := Nat.cast_pos.mpr chkBBlk_pos
    positivity
  refine ⟨K0 * (2 ^ (chkBBlk + 5) * Cp + 1), by positivity, fun n N_tgt hNt => ?_⟩
  have hNtR : (N_tgt : ℝ) ≤ 12 * (n : ℝ) ^ 2 + 1 := by exact_mod_cast hNt
  have hn1_ge : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hpoly_le :
      64 * (chkBBlk : ℝ) * (12 * (n : ℝ) ^ 2 + 1) * ((n : ℝ) + 1) ^ 2 +
      (8 * ((n : ℝ) + 1)) ^ chkBBlk * (12 * (n : ℝ) ^ 2 + 20) +
      (8 * ((n : ℝ) + 1)) ^ (chkBBlk + 1) * (12 * (n : ℝ) ^ 2 + 20) *
        ((n : ℝ) + (N_tgt : ℝ) + (chkBBlk : ℝ) + 2) ≤
      (64 * (chkBBlk : ℝ) * 13 + 8 ^ chkBBlk * 32 +
        8 ^ (chkBBlk + 1) * 32 * (14 + (chkBBlk : ℝ) + 2)) *
          ((n : ℝ) + 1) ^ (chkBBlk + 5) := by
    have hsq : 12 * (n : ℝ) ^ 2 + 1 ≤ 13 * ((n : ℝ) + 1) ^ 2 := by
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; nlinarith
    have hsq2 : 12 * (n : ℝ) ^ 2 + 20 ≤ 32 * ((n : ℝ) + 1) ^ 2 := by
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; nlinarith
    have hlin : (n : ℝ) + (N_tgt : ℝ) + (chkBBlk : ℝ) + 2 ≤
        (14 + (chkBBlk : ℝ) + 2) * ((n : ℝ) + 1) ^ 2 := by
      have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hB : (0 : ℝ) ≤ (chkBBlk : ℝ) := Nat.cast_nonneg chkBBlk
      nlinarith
    have hp1 : ((n : ℝ) + 1) ^ 4 ≤ ((n : ℝ) + 1) ^ (chkBBlk + 5) :=
      pow_le_pow_right₀ hn1_ge (by omega)
    have hp2 : ((n : ℝ) + 1) ^ (chkBBlk + 2) ≤ ((n : ℝ) + 1) ^ (chkBBlk + 5) :=
      pow_le_pow_right₀ hn1_ge (by omega)
    have h1 : 64 * (chkBBlk : ℝ) * (12 * (n : ℝ) ^ 2 + 1) * ((n : ℝ) + 1) ^ 2 ≤
        64 * (chkBBlk : ℝ) * 13 * ((n : ℝ) + 1) ^ (chkBBlk + 5) := by
      have hB : (0 : ℝ) ≤ (chkBBlk : ℝ) := Nat.cast_nonneg _
      have ha : 64 * (chkBBlk : ℝ) * (12 * (n : ℝ) ^ 2 + 1) * ((n : ℝ) + 1) ^ 2 ≤
          64 * (chkBBlk : ℝ) * 13 * ((n : ℝ) + 1) ^ 4 := by
        calc _ ≤ 64 * (chkBBlk : ℝ) * (13 * ((n : ℝ) + 1) ^ 2) * ((n : ℝ) + 1) ^ 2 := by gcongr
          _ = _ := by ring
      exact ha.trans (by gcongr)
    have h2 : (8 * ((n : ℝ) + 1)) ^ chkBBlk * (12 * (n : ℝ) ^ 2 + 20) ≤
        8 ^ chkBBlk * 32 * ((n : ℝ) + 1) ^ (chkBBlk + 5) := by
      rw [mul_pow]
      have ha : 8 ^ chkBBlk * ((n : ℝ) + 1) ^ chkBBlk * (12 * (n : ℝ) ^ 2 + 20) ≤
          8 ^ chkBBlk * 32 * ((n : ℝ) + 1) ^ (chkBBlk + 2) := by
        calc _ ≤ 8 ^ chkBBlk * ((n : ℝ) + 1) ^ chkBBlk * (32 * ((n : ℝ) + 1) ^ 2) := by gcongr
          _ = _ := by rw [pow_add]; ring
      exact ha.trans (by gcongr)
    have h3 : (8 * ((n : ℝ) + 1)) ^ (chkBBlk + 1) * (12 * (n : ℝ) ^ 2 + 20) *
        ((n : ℝ) + (N_tgt : ℝ) + (chkBBlk : ℝ) + 2) ≤
        8 ^ (chkBBlk + 1) * 32 * (14 + (chkBBlk : ℝ) + 2) * ((n : ℝ) + 1) ^ (chkBBlk + 5) := by
      rw [mul_pow]
      calc _ ≤ 8 ^ (chkBBlk + 1) * ((n : ℝ) + 1) ^ (chkBBlk + 1) * (32 * ((n : ℝ) + 1) ^ 2) *
              ((14 + (chkBBlk : ℝ) + 2) * ((n : ℝ) + 1) ^ 2) := by gcongr
        _ = _ := by rw [show chkBBlk + 5 = (chkBBlk + 1) + 2 + 2 by omega, pow_add, pow_add]; ring
    linarith
  have hn1_pow : ((n : ℝ) + 1) ^ (chkBBlk + 5) ≤
      (2 ^ (chkBBlk + 5) * Cp + 1) *
        (2 : ℝ) ^ (((48884 / 100000 : ℝ) - (certBTau + 2 / 1000000)) * (n : ℝ)) := by
    by_cases hn0 : n = 0
    · subst hn0
      simp only [Nat.cast_zero, zero_add, one_pow, mul_zero, Real.rpow_zero, mul_one]
      linarith [show (0 : ℝ) ≤ 2 ^ (chkBBlk + 5) * Cp by positivity]
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn0)
      have h1 : ((n : ℝ) + 1) ^ (chkBBlk + 5) ≤ 2 ^ (chkBBlk + 5) * (n : ℝ) ^ (chkBBlk + 5) := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) _
      have h2 := mul_le_mul_of_nonneg_left (hpow n) (by positivity : (0 : ℝ) ≤ 2 ^ (chkBBlk + 5))
      have hnn := (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2)
        (((48884 / 100000 : ℝ) - (certBTau + 2 / 1000000)) * (n : ℝ))).le
      nlinarith
  unfold chkWorkCap chkWorkExpBound
  have hexp_split : (2 : ℝ) ^ ((certBTau + 2 / 1000000 : ℝ) * (n : ℝ) + 200) =
      (2 : ℝ) ^ (200 : ℝ) * (2 : ℝ) ^ ((certBTau + 2 / 1000000 : ℝ) * (n : ℝ)) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_comm]
  rw [hexp_split]
  have h1 : 96 * ((Fintype.card ChkPat : ℝ) *
      ((64 * (chkBBlk : ℝ) * (12 * (n : ℝ) ^ 2 + 1) * ((n : ℝ) + 1) ^ 2 +
        (8 * ((n : ℝ) + 1)) ^ chkBBlk * (12 * (n : ℝ) ^ 2 + 20) +
        (8 * ((n : ℝ) + 1)) ^ (chkBBlk + 1) * (12 * (n : ℝ) ^ 2 + 20) *
          ((n : ℝ) + (N_tgt : ℝ) + (chkBBlk : ℝ) + 2)) *
        ((2 : ℝ) ^ (200 : ℝ) * (2 : ℝ) ^ ((certBTau + 2 / 1000000 : ℝ) * (n : ℝ))))) ≤
      K0 * ((n : ℝ) + 1) ^ (chkBBlk + 5) *
        (2 : ℝ) ^ ((certBTau + 2 / 1000000 : ℝ) * (n : ℝ)) := by
    dsimp only [K0]
    have hnn : 0 ≤ 96 * (Fintype.card ChkPat : ℝ) * ((2 : ℝ) ^ (200 : ℝ) *
        (2 : ℝ) ^ ((certBTau + 2 / 1000000 : ℝ) * (n : ℝ))) := by positivity
    linarith [mul_le_mul_of_nonneg_left hpoly_le hnn]
  have hpow_sum :
      (2 : ℝ) ^ (((48884 / 100000 : ℝ) - (certBTau + 2 / 1000000)) * (n : ℝ)) *
      (2 : ℝ) ^ ((certBTau + 2 / 1000000 : ℝ) * (n : ℝ)) =
      (2 : ℝ) ^ ((48884 / 100000 : ℝ) * (n : ℝ)) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
  refine h1.trans ?_
  calc
    K0 * ((n : ℝ) + 1) ^ (chkBBlk + 5) * (2 : ℝ) ^ ((certBTau + 2 / 1000000 : ℝ) * (n : ℝ))
        ≤ K0 * ((2 ^ (chkBBlk + 5) * Cp + 1) *
            (2 : ℝ) ^ (((48884 / 100000 : ℝ) - (certBTau + 2 / 1000000)) * (n : ℝ))) *
          (2 : ℝ) ^ ((certBTau + 2 / 1000000 : ℝ) * (n : ℝ)) := by gcongr
    _ = K0 * (2 ^ (chkBBlk + 5) * Cp + 1) *
          ((2 : ℝ) ^ (((48884 / 100000 : ℝ) - (certBTau + 2 / 1000000)) * (n : ℝ)) *
           (2 : ℝ) ^ ((certBTau + 2 / 1000000 : ℝ) * (n : ℝ))) := by ring
    _ = K0 * (2 ^ (chkBBlk + 5) * Cp + 1) * (2 : ℝ) ^ ((48884 / 100000 : ℝ) * (n : ℝ)) := by
          rw [hpow_sum]

/-! ### Part 2: Expected Match-Set Size & Modular Expected Phase 5 Raw Work Bound -/

/-- Expected cardinality of `chkMatchSet` over `ChkCoins Q n`. -/
theorem expected_chkMatchSet_coins_le (GS : GroupSplit G Q) (b : Fin n → G) (π : ChkPat)
    (hn1 : 1 ≤ n) (hS : chkSplitS n π ≤ GS.maxS)
    (hG_ub : (Fintype.card G : ℝ) ≤ 4 * (12 * (n : ℝ) ^ 2 + 1) *
      (2 : ℝ) ^ (certBEta * (n : ℝ))) :
    unifAvg (fun ω : ChkCoins Q n => ((chkMatchSet GS b ω.1 ω.2.1 π).card : ℝ)) ≤
      (8 * (n : ℝ)) ^ chkBBlk * (8 * (12 * (n : ℝ) ^ 2 + 1)) *
        (2 : ℝ) ^ ((certBEta + 4 * chkEps) * (n : ℝ) -
          ∑ r ∈ chkActiveBlocks n π, patU n π r) := by
  let _ := GS.instFintypeH (chkSplitS n π)
  let _ := GS.instFintypeL (chkSplitS n π)
  let eAssoc : ChkCoins Q n ≃
      ((Fin n → ZMod Q) × (Fin (chkMaxBlockShifts n) → Fin n → ZMod Q)) ×
      (Fin (chkNumSamples n) → Fin (Nat.factorial (chkMaxMatchBound n))) :=
    (Equiv.prodAssoc _ _ _).symm
  rw [← unifAvg_equiv eAssoc.symm (fun ω : ChkCoins Q n =>
    ((chkMatchSet GS b ω.1 ω.2.1 π).card : ℝ))]
  simp only [eAssoc, Equiv.symm_symm, Equiv.prodAssoc_apply]
  rw [unifAvg_prod (fun (p : (Fin n → ZMod Q) ×
      (Fin (chkMaxBlockShifts n) → Fin n → ZMod Q))
    (_ : Fin (chkNumSamples n) → Fin (Nat.factorial (chkMaxMatchBound n))) =>
    ((chkMatchSet GS b p.1 p.2 π).card : ℝ))]
  simp_rw [unifAvg_const]
  refine (expected_matchSet_le GS b π).trans ?_
  have hBkt := card_chkBkt_le hn1 π
  have hprod_le := GS.cardProd_le (chkSplitS n π) (chkSplitS_pos n π) hS
  have hprod2 : (Fintype.card (GS.splitH (chkSplitS n π)) : ℝ) *
      (Fintype.card (GS.splitL (chkSplitS n π)) : ℝ) ≤
      8 * (12 * (n : ℝ) ^ 2 + 1) * (2 : ℝ) ^ (certBEta * (n : ℝ)) := by linarith
  set R := chkActiveBlocks n π
  have hcard_R : ∑ r ∈ R, ((chkBlk n r).card : ℝ) ≤ (n : ℝ) :=
    (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _).trans_eq
      (by exact_mod_cast chkBlk_sum_card n)
  have hneg : -(∑ r ∈ R, (patA n π r + patE n π r - 2 * chkEps * ((chkBlk n r).card : ℝ))) ≤
      -(∑ r ∈ R, (patA n π r + patE n π r)) + 2 * chkEps * (n : ℝ) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; have := chkEps_pos; nlinarith
  have hU_eq : (∑ r ∈ R, patD n π r) - (∑ r ∈ R, (patA n π r + patE n π r)) =
      -(∑ r ∈ R, patU n π r) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ => by rw [patU_eq]; ring
  calc
    (Fintype.card (ChkBkt n π) : ℝ) * (Fintype.card (GS.splitH (chkSplitS n π)) : ℝ) *
      (Fintype.card (GS.splitL (chkSplitS n π)) : ℝ) *
      (2 : ℝ) ^ (-(∑ r ∈ R, (patA n π r + patE n π r - 2 * chkEps * ((chkBlk n r).card : ℝ))))
        = (Fintype.card (ChkBkt n π) : ℝ) *
          ((Fintype.card (GS.splitH (chkSplitS n π)) : ℝ) *
            (Fintype.card (GS.splitL (chkSplitS n π)) : ℝ)) *
          (2 : ℝ) ^ (-(∑ r ∈ R, (patA n π r + patE n π r -
            2 * chkEps * ((chkBlk n r).card : ℝ)))) := by ring
    _ ≤ ((8 * (n : ℝ)) ^ chkBBlk *
          (2 : ℝ) ^ ((∑ r ∈ R, patD n π r) + 2 * chkEps * (n : ℝ))) *
        (8 * (12 * (n : ℝ) ^ 2 + 1) * (2 : ℝ) ^ (certBEta * (n : ℝ))) *
        (2 : ℝ) ^ (-(∑ r ∈ R, (patA n π r + patE n π r)) + 2 * chkEps * (n : ℝ)) := by
          have hnn1 : 0 ≤ (2 : ℝ) ^ (-(∑ r ∈ R, (patA n π r + patE n π r - 2 * chkEps *
              ((chkBlk n r).card : ℝ)))) := (Real.rpow_pos_of_pos (by norm_num) _).le
          exact mul_le_mul (mul_le_mul hBkt hprod2 (by positivity) (by positivity))
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) hneg) hnn1 (by positivity)
    _ = (8 * (n : ℝ)) ^ chkBBlk * (8 * (12 * (n : ℝ) ^ 2 + 1)) *
          ((2 : ℝ) ^ ((∑ r ∈ R, patD n π r) + 2 * chkEps * (n : ℝ)) *
           (2 : ℝ) ^ (certBEta * (n : ℝ)) *
           (2 : ℝ) ^ (-(∑ r ∈ R, (patA n π r + patE n π r)) + 2 * chkEps * (n : ℝ))) := by ring
    _ = (8 * (n : ℝ)) ^ chkBBlk * (8 * (12 * (n : ℝ) ^ 2 + 1)) *
          (2 : ℝ) ^ ((certBEta + 4 * chkEps) * (n : ℝ) - ∑ r ∈ R, patU n π r) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 2; linarith

private lemma chkBlockShifts_sum_le {n : ℕ} (hn1 : 1 ≤ n) (π : ChkPat) :
    ∑ r ∈ chkActiveBlocks n π, (chkBlockShifts n π r : ℝ) ≤
      8 * (chkBBlk : ℝ) * ((n : ℝ) + 1) * (2 : ℝ) ^ ((4 / 10000000 : ℝ) * (n : ℝ) + 34) := by
  set R := chkActiveBlocks n π
  have hterm : ∀ r ∈ R, (chkBlockShifts n π r : ℝ) ≤
      8 * ((n : ℝ) + 1) * (2 : ℝ) ^ ((4 / 10000000 : ℝ) * (n : ℝ) + 34) := fun r _ => by
    refine (chkBlockShifts_le_real hn1 π r).trans ?_
    have hD := (patD_bounds n π r).2
    have hdiv : ((n / chkBBlk : ℕ) : ℝ) ≤ (n : ℝ) / (chkBBlk : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr chkBBlk_pos)]
      exact_mod_cast (show (n / chkBBlk) * chkBBlk ≤ n by
        rw [mul_comm]; exact Nat.mul_div_le n chkBBlk)
    have hcard : ((chkBlk n r).card : ℝ) ≤ (n : ℝ) / (chkBBlk : ℝ) + 1 := by
      have := (Nat.cast_le (α := ℝ)).mpr (chkBlk_card_le n r)
      push_cast at this; linarith
    refine mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
      (Real.rpow_pos_of_pos (by norm_num) _).le (by positivity)
    have hB_cast : (chkBBlk : ℝ) = 100000000 := by exact_mod_cast chkBBlk_eq
    rw [hB_cast] at hcard; rw [chkEps_eq]
    have hnn : (0 : ℝ) ≤ ((chkBlk n r).card : ℝ) := Nat.cast_nonneg _
    nlinarith
  calc
    ∑ r ∈ R, (chkBlockShifts n π r : ℝ)
        ≤ ∑ _r ∈ R, (8 * ((n : ℝ) + 1) * (2 : ℝ) ^ ((4 / 10000000 : ℝ) * (n : ℝ) + 34)) :=
          Finset.sum_le_sum hterm
    _ = (R.card : ℝ) * (8 * ((n : ℝ) + 1) * (2 : ℝ) ^ ((4 / 10000000 : ℝ) * (n : ℝ) + 34)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (chkBBlk : ℝ) * (8 * ((n : ℝ) + 1) *
          (2 : ℝ) ^ ((4 / 10000000 : ℝ) * (n : ℝ) + 34)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast ((Finset.card_le_univ R).trans_eq (Fintype.card_fin chkBBlk))
    _ = 8 * (chkBBlk : ℝ) * ((n : ℝ) + 1) *
          (2 : ℝ) ^ ((4 / 10000000 : ℝ) * (n : ℝ) + 34) := by ring

omit [NeZero Q] in
private lemma chkSplit_cards_le (GS : GroupSplit G Q) (π : ChkPat) (hn : 40 ≤ n)
    (hpoly : GS.splitPoly ≤ 12 * n ^ 2 + 1) (hS : chkSplitS n π ≤ GS.maxS)
    (hG_ub : (Fintype.card G : ℝ) ≤ 4 * (12 * (n : ℝ) ^ 2 + 1) *
      (2 : ℝ) ^ (certBEta * (n : ℝ))) :
    let _ := GS.instFintypeH (chkSplitS n π)
    let _ := GS.instFintypeL (chkSplitS n π)
    let alphaSum := ∑ r ∈ chkActiveBlocks n π, patAlpha n π r
    let gammaSum := ∑ r ∈ chkActiveBlocks n π, patGamma n π r
    alphaSum + gammaSum ≤ certBVcap * (n : ℝ) ∧
    (Fintype.card (GS.splitH (chkSplitS n π)) : ℝ) ≤
      (12 * (n : ℝ) ^ 2 + 1) * (2 : ℝ) ^ (certBTau * (n : ℝ) - alphaSum) ∧
    (Fintype.card (GS.splitL (chkSplitS n π)) : ℝ) ≤
      16 * (12 * (n : ℝ) ^ 2 + 1) * (2 : ℝ) ^ ((certBEta - certBTau) * (n : ℝ) + alphaSum) := by
  intro _ _ alphaSum gammaSum
  have hpolyR : (GS.splitPoly : ℝ) ≤ 12 * (n : ℝ) ^ 2 + 1 := by exact_mod_cast hpoly
  have hSbd := chkSplitS_bounds hn π
  have hBv : 0 < certBVcap * (n : ℝ) := by rw [certBVcap_eq]; positivity
  have hdic := selectBlocks_dichotomy (patU n π) (patV n π) (patV_nonneg n π) hBv
  have hag_le : alphaSum + gammaSum ≤ certBVcap * (n : ℝ) := by
    have hsum : alphaSum + gammaSum = ∑ r ∈ chkActiveBlocks n π, patV n π r := by
      dsimp only [alphaSum, gammaSum]; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ => (patV_eq n π r).symm
    rw [hsum, chkActiveBlocks_def n π]
    exact hdic.1
  have hcardH : (Fintype.card (GS.splitH (chkSplitS n π)) : ℝ) ≤
      (12 * (n : ℝ) ^ 2 + 1) * (2 : ℝ) ^ (certBTau * (n : ℝ) - alphaSum) :=
    (GS.cardH_le _ (chkSplitS_pos n π)).trans (mul_le_mul hpolyR hSbd.2.1
      (Nat.cast_nonneg _) (by positivity))
  have hcardL : (Fintype.card (GS.splitL (chkSplitS n π)) : ℝ) ≤
      16 * (12 * (n : ℝ) ^ 2 + 1) * (2 : ℝ) ^ ((certBEta - certBTau) * (n : ℝ) + alphaSum) := by
    refine (GS.cardL_le _ (chkSplitS_pos n π) hS).trans ?_
    have hden_pos : 0 < (1 / 2 : ℝ) * (2 : ℝ) ^ (certBTau * (n : ℝ) - alphaSum) := by positivity
    calc
      2 * (Fintype.card G : ℝ) / (chkSplitS n π : ℝ)
          ≤ 2 * (4 * (12 * (n : ℝ) ^ 2 + 1) * (2 : ℝ) ^ (certBEta * (n : ℝ))) /
              ((1 / 2 : ℝ) * (2 : ℝ) ^ (certBTau * (n : ℝ) - alphaSum)) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hG_ub (by norm_num))
              hden_pos hSbd.1
      _ = 16 * (12 * (n : ℝ) ^ 2 + 1) *
            ((2 : ℝ) ^ (certBEta * (n : ℝ)) / (2 : ℝ) ^ (certBTau * (n : ℝ) - alphaSum)) := by
            ring
      _ = 16 * (12 * (n : ℝ) ^ 2 + 1) *
            (2 : ℝ) ^ ((certBEta - certBTau) * (n : ℝ) + alphaSum) := by
            rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
            congr 2; ring
  exact ⟨hag_le, hcardH, hcardL⟩

omit [NeZero Q] in
private lemma expected_chkPat_scan_le (GS : GroupSplit G Q) (π : ChkPat) (hn : 40 ≤ n)
    (hpoly : GS.splitPoly ≤ 12 * n ^ 2 + 1) (hS : chkSplitS n π ≤ GS.maxS)
    (hG_ub : (Fintype.card G : ℝ) ≤ 4 * (12 * (n : ℝ) ^ 2 + 1) *
      (2 : ℝ) ^ (certBEta * (n : ℝ))) :
    let _ := GS.instFintypeH (chkSplitS n π)
    let _ := GS.instFintypeL (chkSplitS n π)
    ((Fintype.card (GS.splitH (chkSplitS n π)) : ℝ) +
     (Fintype.card (GS.splitL (chkSplitS n π)) : ℝ)) *
      (∑ r ∈ chkActiveBlocks n π, (chkBlockShifts n π r : ℝ)) * ((n : ℝ) + 1) ≤
      64 * (chkBBlk : ℝ) * (12 * (n : ℝ) ^ 2 + 1) * ((n : ℝ) + 1) ^ 2 *
        (2 : ℝ) ^ ((certBTau + 2 / 1000000 : ℝ) * (n : ℝ) + 200) := by
  let _ := GS.instFintypeH (chkSplitS n π)
  let _ := GS.instFintypeL (chkSplitS n π)
  have hn1 : 1 ≤ n := by omega
  obtain ⟨hag_le, hcardH, hcardL⟩ := chkSplit_cards_le GS π hn hpoly hS hG_ub
  have halpha_nn : 0 ≤ ∑ r ∈ chkActiveBlocks n π, patAlpha n π r :=
    Finset.sum_nonneg fun r _ => patAlpha_nonneg n π r
  have hgam_nn : 0 ≤ ∑ r ∈ chkActiveBlocks n π, patGamma n π r :=
    Finset.sum_nonneg fun r _ => patGamma_nonneg n π r
  have hcardH_tau : (Fintype.card (GS.splitH (chkSplitS n π)) : ℝ) ≤
      (12 * (n : ℝ) ^ 2 + 1) * (2 : ℝ) ^ (certBTau * (n : ℝ)) :=
    hcardH.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (by positivity))
  have hcardL_tau : (Fintype.card (GS.splitL (chkSplitS n π)) : ℝ) ≤
      16 * (12 * (n : ℝ) ^ 2 + 1) * (2 : ℝ) ^ (certBTau * (n : ℝ)) := by
    refine hcardL.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) (by positivity))
    rw [certBVcap_eq] at hag_le; rw [certBEta_eq, certBTau_eq]; linarith
  have hHL : (Fintype.card (GS.splitH (chkSplitS n π)) : ℝ) +
      (Fintype.card (GS.splitL (chkSplitS n π)) : ℝ) ≤
      17 * (12 * (n : ℝ) ^ 2 + 1) * (2 : ℝ) ^ (certBTau * (n : ℝ)) := by linarith
  have hmSum := chkBlockShifts_sum_le hn1 π
  have hadd : (2 : ℝ) ^ (certBTau * (n : ℝ)) * (2 : ℝ) ^ ((4 / 10000000 : ℝ) * (n : ℝ) + 34) =
      (2 : ℝ) ^ (34 : ℝ) * (2 : ℝ) ^ ((certBTau + 4 / 10000000 : ℝ) * (n : ℝ)) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  calc
    ((Fintype.card (GS.splitH (chkSplitS n π)) : ℝ) +
      (Fintype.card (GS.splitL (chkSplitS n π)) : ℝ)) *
      (∑ r ∈ chkActiveBlocks n π, (chkBlockShifts n π r : ℝ)) * ((n : ℝ) + 1)
        ≤ (17 * (12 * (n : ℝ) ^ 2 + 1) * (2 : ℝ) ^ (certBTau * (n : ℝ))) *
          (8 * (chkBBlk : ℝ) * ((n : ℝ) + 1) *
            (2 : ℝ) ^ ((4 / 10000000 : ℝ) * (n : ℝ) + 34)) * ((n : ℝ) + 1) := by
          have hnn1 : 0 ≤ ∑ r ∈ chkActiveBlocks n π, (chkBlockShifts n π r : ℝ) :=
            Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
          gcongr
    _ = 136 * (chkBBlk : ℝ) * (12 * (n : ℝ) ^ 2 + 1) * ((n : ℝ) + 1) ^ 2 *
          ((2 : ℝ) ^ (certBTau * (n : ℝ)) *
            (2 : ℝ) ^ ((4 / 10000000 : ℝ) * (n : ℝ) + 34)) := by ring
    _ = (136 * (2 : ℝ) ^ (34 : ℝ)) * ((chkBBlk : ℝ) * (12 * (n : ℝ) ^ 2 + 1) *
          ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ ((certBTau + 4 / 10000000 : ℝ) * (n : ℝ))) := by
          rw [hadd]; ring
    _ ≤ (64 * (2 : ℝ) ^ (200 : ℝ)) * ((chkBBlk : ℝ) * (12 * (n : ℝ) ^ 2 + 1) *
          ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ ((certBTau + 2 / 1000000 : ℝ) * (n : ℝ))) :=
          mul_le_mul (by norm_num) (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (by positivity))
            (by positivity) (by positivity)
    _ = 64 * (chkBBlk : ℝ) * (12 * (n : ℝ) ^ 2 + 1) * ((n : ℝ) + 1) ^ 2 *
          (2 : ℝ) ^ ((certBTau + 2 / 1000000 : ℝ) * (n : ℝ) + 200) := by
          rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; ring

private lemma expected_chkPat_list_le (GS : GroupSplit G Q) (b : Fin n → G) (π : ChkPat)
    (hn : 40 ≤ n) (hpoly : GS.splitPoly ≤ 12 * n ^ 2 + 1) (hS : chkSplitS n π ≤ GS.maxS)
    (hG_ub : (Fintype.card G : ℝ) ≤ 4 * (12 * (n : ℝ) ^ 2 + 1) *
      (2 : ℝ) ^ (certBEta * (n : ℝ))) :
    unifAvg (fun ω : ChkCoins Q n =>
      (∑ ν : ChkBkt n π, ((chkListA GS b ω.1 ω.2.1 π ν).card : ℝ)) +
      (∑ ν : ChkBkt n π, ((chkListB GS b ω.2.1 π ν).card : ℝ))) ≤
      (8 * ((n : ℝ) + 1)) ^ chkBBlk * (12 * (n : ℝ) ^ 2 + 20) *
        (2 : ℝ) ^ ((certBTau + 2 / 1000000 : ℝ) * (n : ℝ) + 200) := by
  let _ := GS.instFintypeH (chkSplitS n π)
  let _ := GS.instFintypeL (chkSplitS n π)
  have hn1 : 1 ≤ n := by omega
  obtain ⟨hag_le, hcardH, hcardL⟩ := chkSplit_cards_le GS π hn hpoly hS hG_ub
  set R := chkActiveBlocks n π
  set alphaSum := ∑ r ∈ R, patAlpha n π r
  set gammaSum := ∑ r ∈ R, patGamma n π r
  have hBkt := card_chkBkt_le hn1 π
  have hcard_R : ∑ r ∈ R, ((chkBlk n r).card : ℝ) ≤ (n : ℝ) :=
    (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _).trans_eq
      (by exact_mod_cast chkBlk_sum_card n)
  have h8 : (8 * (n : ℝ)) ^ chkBBlk ≤ (8 * ((n : ℝ) + 1)) ^ chkBBlk :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have hListA : unifAvg (fun ω : ChkCoins Q n =>
      ∑ ν : ChkBkt n π, ((chkListA GS b ω.1 ω.2.1 π ν).card : ℝ)) ≤
      (8 * ((n : ℝ) + 1)) ^ chkBBlk * (12 * (n : ℝ) ^ 2 + 1) *
        (2 : ℝ) ^ ((certBTau + 3 * chkEps) * (n : ℝ)) := by
    rw [unifAvg_prod (fun (φ : Fin n → ZMod Q)
      (p2 : (Fin (chkMaxBlockShifts n) → Fin n → ZMod Q) ×
        (Fin (chkNumSamples n) → Fin (Nat.factorial (chkMaxMatchBound n)))) =>
      ∑ ν : ChkBkt n π, ((chkListA GS b φ p2.1 π ν).card : ℝ))]
    refine (unifAvg_le_of_pointwise fun φ => ?_).trans_eq (unifAvg_const _)
    rw [unifAvg_prod (fun (θ : Fin (chkMaxBlockShifts n) → Fin n → ZMod Q)
      (_ : Fin (chkNumSamples n) → Fin (Nat.factorial (chkMaxMatchBound n))) =>
      ∑ ν : ChkBkt n π, ((chkListA GS b φ θ π ν).card : ℝ))]
    simp_rw [unifAvg_const]
    refine (expected_listA_le GS b φ π).trans ?_
    have hDA : (∑ r ∈ R, patD n π r) - (∑ r ∈ R, patA n π r) ≤ alphaSum := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_le_sum fun r _ => patAlpha_ge_sub n π r
    have hneg : -(∑ r ∈ R, (patA n π r - chkEps * ((chkBlk n r).card : ℝ))) ≤
        -(∑ r ∈ R, patA n π r) + chkEps * (n : ℝ) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; have := chkEps_pos; nlinarith
    have hpow_comb :
        (2 : ℝ) ^ ((∑ r ∈ R, patD n π r) + 2 * chkEps * (n : ℝ)) *
        (2 : ℝ) ^ (certBTau * (n : ℝ) - alphaSum) *
        (2 : ℝ) ^ (-(∑ r ∈ R, patA n π r) + chkEps * (n : ℝ)) ≤
        (2 : ℝ) ^ ((certBTau + 3 * chkEps) * (n : ℝ)) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    calc
      (Fintype.card (ChkBkt n π) : ℝ) * (Fintype.card (GS.splitH (chkSplitS n π)) : ℝ) *
        (2 : ℝ) ^ (-(∑ r ∈ R, (patA n π r - chkEps * ((chkBlk n r).card : ℝ))))
          ≤ ((8 * (n : ℝ)) ^ chkBBlk *
              (2 : ℝ) ^ ((∑ r ∈ R, patD n π r) + 2 * chkEps * (n : ℝ))) *
            ((12 * (n : ℝ) ^ 2 + 1) * (2 : ℝ) ^ (certBTau * (n : ℝ) - alphaSum)) *
            (2 : ℝ) ^ (-(∑ r ∈ R, patA n π r) + chkEps * (n : ℝ)) :=
            mul_le_mul (mul_le_mul hBkt hcardH (Nat.cast_nonneg _) (by positivity))
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) hneg) (by positivity) (by positivity)
      _ = ((8 * (n : ℝ)) ^ chkBBlk * (12 * (n : ℝ) ^ 2 + 1)) *
            ((2 : ℝ) ^ ((∑ r ∈ R, patD n π r) + 2 * chkEps * (n : ℝ)) *
             (2 : ℝ) ^ (certBTau * (n : ℝ) - alphaSum) *
             (2 : ℝ) ^ (-(∑ r ∈ R, patA n π r) + chkEps * (n : ℝ))) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right h8 (by positivity)) hpow_comb
            (by positivity) (by positivity)
  have hListB : unifAvg (fun ω : ChkCoins Q n =>
      ∑ ν : ChkBkt n π, ((chkListB GS b ω.2.1 π ν).card : ℝ)) ≤
      (8 * ((n : ℝ) + 1)) ^ chkBBlk * (16 * (12 * (n : ℝ) ^ 2 + 1)) *
        (2 : ℝ) ^ ((certBTau + 3 * chkEps) * (n : ℝ)) := by
    rw [unifAvg_prod (fun (_ : Fin n → ZMod Q)
      (p2 : (Fin (chkMaxBlockShifts n) → Fin n → ZMod Q) ×
        (Fin (chkNumSamples n) → Fin (Nat.factorial (chkMaxMatchBound n)))) =>
      ∑ ν : ChkBkt n π, ((chkListB GS b p2.1 π ν).card : ℝ)), unifAvg_const]
    rw [unifAvg_prod (fun (θ : Fin (chkMaxBlockShifts n) → Fin n → ZMod Q)
      (_ : Fin (chkNumSamples n) → Fin (Nat.factorial (chkMaxMatchBound n))) =>
      ∑ ν : ChkBkt n π, ((chkListB GS b θ π ν).card : ℝ))]
    simp_rw [unifAvg_const]
    refine (expected_listB_le GS b π).trans ?_
    have hDE : (∑ r ∈ R, patD n π r) - (∑ r ∈ R, patE n π r) ≤ gammaSum := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_le_sum fun r _ => patGamma_ge_sub n π r
    have hneg : -(∑ r ∈ R, (patE n π r - chkEps * ((chkBlk n r).card : ℝ))) ≤
        -(∑ r ∈ R, patE n π r) + chkEps * (n : ℝ) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; have := chkEps_pos; nlinarith
    have hpow_comb :
        (2 : ℝ) ^ ((∑ r ∈ R, patD n π r) + 2 * chkEps * (n : ℝ)) *
        (2 : ℝ) ^ ((certBEta - certBTau) * (n : ℝ) + alphaSum) *
        (2 : ℝ) ^ (-(∑ r ∈ R, patE n π r) + chkEps * (n : ℝ)) ≤
        (2 : ℝ) ^ ((certBTau + 3 * chkEps) * (n : ℝ)) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      rw [certBVcap_eq] at hag_le; rw [certBEta_eq, certBTau_eq]; linarith
    calc
      (Fintype.card (ChkBkt n π) : ℝ) * (Fintype.card (GS.splitL (chkSplitS n π)) : ℝ) *
        (2 : ℝ) ^ (-(∑ r ∈ R, (patE n π r - chkEps * ((chkBlk n r).card : ℝ))))
          ≤ ((8 * (n : ℝ)) ^ chkBBlk *
              (2 : ℝ) ^ ((∑ r ∈ R, patD n π r) + 2 * chkEps * (n : ℝ))) *
            (16 * (12 * (n : ℝ) ^ 2 + 1) *
              (2 : ℝ) ^ ((certBEta - certBTau) * (n : ℝ) + alphaSum)) *
            (2 : ℝ) ^ (-(∑ r ∈ R, patE n π r) + chkEps * (n : ℝ)) :=
            mul_le_mul (mul_le_mul hBkt hcardL (Nat.cast_nonneg _) (by positivity))
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) hneg) (by positivity) (by positivity)
      _ = ((8 * (n : ℝ)) ^ chkBBlk * (16 * (12 * (n : ℝ) ^ 2 + 1))) *
            ((2 : ℝ) ^ ((∑ r ∈ R, patD n π r) + 2 * chkEps * (n : ℝ)) *
             (2 : ℝ) ^ ((certBEta - certBTau) * (n : ℝ) + alphaSum) *
             (2 : ℝ) ^ (-(∑ r ∈ R, patE n π r) + chkEps * (n : ℝ))) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right h8 (by positivity)) hpow_comb
            (by positivity) (by positivity)
  rw [unifAvg_add]
  have h17 : 17 * (12 * (n : ℝ) ^ 2 + 1) ≤ (12 * (n : ℝ) ^ 2 + 20) * (2 : ℝ) ^ (200 : ℝ) := by
    have : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _; norm_num; linarith
  have hexp : (2 : ℝ) ^ ((certBTau + 3 * chkEps) * (n : ℝ)) ≤
      (2 : ℝ) ^ ((certBTau + 2 / 1000000 : ℝ) * (n : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [chkEps_eq]; nlinarith)
  calc
    unifAvg (fun ω : ChkCoins Q n => ∑ ν, ((chkListA GS b ω.1 ω.2.1 π ν).card : ℝ)) +
      unifAvg (fun ω : ChkCoins Q n => ∑ ν, ((chkListB GS b ω.2.1 π ν).card : ℝ))
        ≤ (8 * ((n : ℝ) + 1)) ^ chkBBlk * (17 * (12 * (n : ℝ) ^ 2 + 1)) *
            (2 : ℝ) ^ ((certBTau + 3 * chkEps) * (n : ℝ)) := by linarith
    _ ≤ (8 * ((n : ℝ) + 1)) ^ chkBBlk * ((12 * (n : ℝ) ^ 2 + 20) * (2 : ℝ) ^ (200 : ℝ)) *
          (2 : ℝ) ^ ((certBTau + 2 / 1000000 : ℝ) * (n : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h17 (by positivity)) hexp
            (Real.rpow_pos_of_pos (by norm_num) _).le (by positivity)
    _ = (8 * ((n : ℝ) + 1)) ^ chkBBlk * (12 * (n : ℝ) ^ 2 + 20) *
          (2 : ℝ) ^ ((certBTau + 2 / 1000000 : ℝ) * (n : ℝ) + 200) := by
          rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; ring

private lemma expected_chkPat_eval_le (GS : GroupSplit G Q) (b : Fin n → G) (N_tgt : ℕ)
    (π : ChkPat) (hn1 : 1 ≤ n) (hS : chkSplitS n π ≤ GS.maxS)
    (hG_ub : (Fintype.card G : ℝ) ≤ 4 * (12 * (n : ℝ) ^ 2 + 1) *
      (2 : ℝ) ^ (certBEta * (n : ℝ))) :
    unifAvg (fun ω : ChkCoins Q n =>
      (letI := Classical.propDecidable (chkIsExact n π)
       if chkIsExact n π then ((chkMatchSet GS b ω.1 ω.2.1 π).card : ℝ)
       else (chkNumSamples n : ℝ)) *
        ((n : ℝ) + (N_tgt : ℝ) + (∑ r ∈ chkActiveBlocks n π, (chkBlockShifts n π r : ℝ)) + 1)) ≤
      (8 * ((n : ℝ) + 1)) ^ (chkBBlk + 1) * (12 * (n : ℝ) ^ 2 + 20) *
        ((n : ℝ) + (N_tgt : ℝ) + (chkBBlk : ℝ) + 2) *
        (2 : ℝ) ^ ((certBTau + 2 / 1000000 : ℝ) * (n : ℝ) + 200) := by
  set R := chkActiveBlocks n π
  have hmSum := chkBlockShifts_sum_le hn1 π
  have hfact_le : (n : ℝ) + (N_tgt : ℝ) + (∑ r ∈ R, (chkBlockShifts n π r : ℝ)) + 1 ≤
      (8 * ((n : ℝ) + 1)) * ((n : ℝ) + (N_tgt : ℝ) + (chkBBlk : ℝ) + 2) *
        (2 : ℝ) ^ ((4 / 10000000 : ℝ) * (n : ℝ) + 34) := by
    have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ ((4 / 10000000 : ℝ) * (n : ℝ) + 34) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    have h1a : (n : ℝ) + (N_tgt : ℝ) + 1 ≤ 8 * ((n : ℝ) + 1) * ((n : ℝ) + (N_tgt : ℝ) + 2) := by
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hNt_nn : (0 : ℝ) ≤ (N_tgt : ℝ) := Nat.cast_nonneg N_tgt
      have h8 : (1 : ℝ) ≤ 8 * ((n : ℝ) + 1) := by linarith
      have hmul := mul_le_mul_of_nonneg_right h8 (by linarith : (0 : ℝ) ≤ (n : ℝ) + (N_tgt : ℝ) + 2)
      linarith
    have h1 : (n : ℝ) + (N_tgt : ℝ) + 1 ≤
        8 * ((n : ℝ) + 1) * ((n : ℝ) + (N_tgt : ℝ) + 2) *
          (2 : ℝ) ^ ((4 / 10000000 : ℝ) * (n : ℝ) + 34) :=
      h1a.trans (le_mul_of_one_le_right (by positivity) h2p)
    have h2 : 8 * (chkBBlk : ℝ) * ((n : ℝ) + 1) *
          (2 : ℝ) ^ ((4 / 10000000 : ℝ) * (n : ℝ) + 34) +
        8 * ((n : ℝ) + 1) * ((n : ℝ) + (N_tgt : ℝ) + 2) *
          (2 : ℝ) ^ ((4 / 10000000 : ℝ) * (n : ℝ) + 34) =
        (8 * ((n : ℝ) + 1)) * ((n : ℝ) + (N_tgt : ℝ) + (chkBBlk : ℝ) + 2) *
          (2 : ℝ) ^ ((4 / 10000000 : ℝ) * (n : ℝ) + 34) := by ring
    linarith
  have hpull : unifAvg (fun ω : ChkCoins Q n =>
      (letI := Classical.propDecidable (chkIsExact n π)
       if chkIsExact n π then ((chkMatchSet GS b ω.1 ω.2.1 π).card : ℝ)
       else (chkNumSamples n : ℝ)) *
        ((n : ℝ) + (N_tgt : ℝ) + (∑ r ∈ R, (chkBlockShifts n π r : ℝ)) + 1)) =
      ((n : ℝ) + (N_tgt : ℝ) + (∑ r ∈ R, (chkBlockShifts n π r : ℝ)) + 1) *
      unifAvg (fun ω : ChkCoins Q n =>
        letI := Classical.propDecidable (chkIsExact n π)
        if chkIsExact n π then ((chkMatchSet GS b ω.1 ω.2.1 π).card : ℝ)
        else (chkNumSamples n : ℝ)) := by
    rw [← unifAvg_mul_left]; exact congrArg unifAvg (funext fun ω => mul_comm _ _)
  rw [hpull]
  have hcnt : unifAvg (fun ω : ChkCoins Q n =>
      letI := Classical.propDecidable (chkIsExact n π)
      if chkIsExact n π then ((chkMatchSet GS b ω.1 ω.2.1 π).card : ℝ)
      else (chkNumSamples n : ℝ)) ≤
      (8 * ((n : ℝ) + 1)) ^ chkBBlk * (12 * (n : ℝ) ^ 2 + 20) *
        (2 : ℝ) ^ ((certBTau + 15 / 10000000 : ℝ) * (n : ℝ) + 104) := by
    by_cases hex : chkIsExact n π
    · simp only [hex, ↓reduceIte]
      refine (expected_chkMatchSet_coins_le GS b π hn1 hS hG_ub).trans ?_
      have hhex0 := (chkIsExact_iff n π).mp hex
      have hdiv : ((n / chkBBlk : ℕ) : ℝ) ≤ (n : ℝ) / (chkBBlk : ℝ) := by
        rw [le_div_iff₀ (Nat.cast_pos.mpr chkBBlk_pos)]
        exact_mod_cast (show (n / chkBBlk) * chkBBlk ≤ n by
          rw [mul_comm]; exact Nat.mul_div_le n chkBBlk)
      have hhex : -(∑ r ∈ R, patU n π r) ≤
          -certBDelta * (n : ℝ) + 100 * ((n : ℝ) / (chkBBlk : ℝ) + 1) := by
        push_cast at hhex0; linarith
      have hpow_comb :
          (2 : ℝ) ^ ((certBEta + 4 * chkEps) * (n : ℝ) - ∑ r ∈ R, patU n π r) ≤
          (2 : ℝ) ^ ((certBTau + 15 / 10000000 : ℝ) * (n : ℝ) + 100) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have hB_cast : (chkBBlk : ℝ) = 100000000 := by exact_mod_cast chkBBlk_eq
        rw [hB_cast, certBDelta_eq] at hhex
        rw [certBEta_eq, certBTau_eq, chkEps_eq]
        linarith
      have h8 : (8 * (n : ℝ)) ^ chkBBlk ≤ (8 * ((n : ℝ) + 1)) ^ chkBBlk :=
        pow_le_pow_left₀ (by positivity) (by linarith) _
      have h8c : 8 * (12 * (n : ℝ) ^ 2 + 1) ≤ (12 * (n : ℝ) ^ 2 + 20) * (2 : ℝ) ^ (4 : ℝ) := by
        have : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _; norm_num; linarith
      have h4 : (2 : ℝ) ^ (4 : ℝ) *
          (2 : ℝ) ^ ((certBTau + 15 / 10000000 : ℝ) * (n : ℝ) + 100) =
          (2 : ℝ) ^ ((certBTau + 15 / 10000000 : ℝ) * (n : ℝ) + 104) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
      calc
        (8 * (n : ℝ)) ^ chkBBlk * (8 * (12 * (n : ℝ) ^ 2 + 1)) *
          (2 : ℝ) ^ ((certBEta + 4 * chkEps) * (n : ℝ) - ∑ r ∈ R, patU n π r)
            ≤ (8 * ((n : ℝ) + 1)) ^ chkBBlk * ((12 * (n : ℝ) ^ 2 + 20) * (2 : ℝ) ^ (4 : ℝ)) *
              (2 : ℝ) ^ ((certBTau + 15 / 10000000 : ℝ) * (n : ℝ) + 100) :=
              mul_le_mul (mul_le_mul h8 h8c (by positivity) (by positivity)) hpow_comb
                (Real.rpow_pos_of_pos (by norm_num) _).le (by positivity)
        _ = (8 * ((n : ℝ) + 1)) ^ chkBBlk * (12 * (n : ℝ) ^ 2 + 20) *
              ((2 : ℝ) ^ (4 : ℝ) *
                (2 : ℝ) ^ ((certBTau + 15 / 10000000 : ℝ) * (n : ℝ) + 100)) := by ring
        _ = _ := by rw [h4]
    · simp only [hex, ↓reduceIte, unifAvg_const]
      refine (chkNumSamples_le n).trans ?_
      have h1 : (1 : ℝ) ≤ (8 * ((n : ℝ) + 1)) ^ chkBBlk :=
        one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have h2 : (2 : ℝ) ≤ (12 * (n : ℝ) ^ 2 + 20) := by
        have : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _; linarith
      have h3 : (2 : ℝ) ^ (certBTau * (n : ℝ)) ≤
          (2 : ℝ) ^ ((certBTau + 15 / 10000000 : ℝ) * (n : ℝ) + 104) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h12 : (2 : ℝ) ≤ (8 * ((n : ℝ) + 1)) ^ chkBBlk * (12 * (n : ℝ) ^ 2 + 20) := by nlinarith
      exact mul_le_mul h12 h3 (by positivity) (by positivity)
  have hcnt_nn : 0 ≤ unifAvg (fun ω : ChkCoins Q n =>
      letI := Classical.propDecidable (chkIsExact n π)
      if chkIsExact n π then ((chkMatchSet GS b ω.1 ω.2.1 π).card : ℝ)
      else (chkNumSamples n : ℝ)) :=
    unifAvg_nonneg fun _ => by split_ifs <;> positivity
  have hcomb_pow : (2 : ℝ) ^ ((4 / 10000000 : ℝ) * (n : ℝ) + 34) *
      (2 : ℝ) ^ ((certBTau + 15 / 10000000 : ℝ) * (n : ℝ) + 104) =
      (2 : ℝ) ^ ((certBTau + 19 / 10000000 : ℝ) * (n : ℝ) + 138) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
  calc
    ((n : ℝ) + (N_tgt : ℝ) + (∑ r ∈ R, (chkBlockShifts n π r : ℝ)) + 1) *
      unifAvg (fun ω : ChkCoins Q n =>
        letI := Classical.propDecidable (chkIsExact n π)
        if chkIsExact n π then ((chkMatchSet GS b ω.1 ω.2.1 π).card : ℝ)
        else (chkNumSamples n : ℝ))
        ≤ ((8 * ((n : ℝ) + 1)) * ((n : ℝ) + (N_tgt : ℝ) + (chkBBlk : ℝ) + 2) *
            (2 : ℝ) ^ ((4 / 10000000 : ℝ) * (n : ℝ) + 34)) *
          ((8 * ((n : ℝ) + 1)) ^ chkBBlk * (12 * (n : ℝ) ^ 2 + 20) *
            (2 : ℝ) ^ ((certBTau + 15 / 10000000 : ℝ) * (n : ℝ) + 104)) :=
          mul_le_mul hfact_le hcnt hcnt_nn (by positivity)
    _ = (8 * ((n : ℝ) + 1)) ^ (chkBBlk + 1) * (12 * (n : ℝ) ^ 2 + 20) *
          ((n : ℝ) + (N_tgt : ℝ) + (chkBBlk : ℝ) + 2) *
          ((2 : ℝ) ^ ((4 / 10000000 : ℝ) * (n : ℝ) + 34) *
            (2 : ℝ) ^ ((certBTau + 15 / 10000000 : ℝ) * (n : ℝ) + 104)) := by rw [pow_succ]; ring
    _ = (8 * ((n : ℝ) + 1)) ^ (chkBBlk + 1) * (12 * (n : ℝ) ^ 2 + 20) *
          ((n : ℝ) + (N_tgt : ℝ) + (chkBBlk : ℝ) + 2) *
          (2 : ℝ) ^ ((certBTau + 19 / 10000000 : ℝ) * (n : ℝ) + 138) := by rw [hcomb_pow]
    _ ≤ (8 * ((n : ℝ) + 1)) ^ (chkBBlk + 1) * (12 * (n : ℝ) ^ 2 + 20) *
          ((n : ℝ) + (N_tgt : ℝ) + (chkBBlk : ℝ) + 2) *
          (2 : ℝ) ^ ((certBTau + 2 / 1000000 : ℝ) * (n : ℝ) + 200) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (by positivity)

/-- Expected Phase 5 raw work is bounded by `chkWorkExpBound n N_tgt`, so Markov gives
`Pr[chkRawWork > chkWorkCap n N_tgt] <= 1 / 96`. -/
theorem expected_chkRawWork_le (GS : GroupSplit G Q) (b : Fin n → G) (N_tgt : ℕ)
    (hn : 40 ≤ n)
    (hpoly : GS.splitPoly ≤ 12 * n ^ 2 + 1)
    (hS : ∀ π : ChkPat, chkSplitS n π ≤ GS.maxS)
    (hG_ub : (Fintype.card G : ℝ) ≤ 4 * (12 * (n : ℝ) ^ 2 + 1) *
      (2 : ℝ) ^ (certBEta * (n : ℝ))) :
    unifAvg (chkRawWork GS b N_tgt) ≤ chkWorkExpBound n N_tgt := by
  have hn1 : 1 ≤ n := by omega
  unfold chkRawWork chkWorkExpBound
  rw [unifAvg_sum]
  have hπ : ∀ π : ChkPat, unifAvg (chkPatRawWork GS b N_tgt π) ≤
      (64 * (chkBBlk : ℝ) * (12 * (n : ℝ) ^ 2 + 1) * ((n : ℝ) + 1) ^ 2 +
        (8 * ((n : ℝ) + 1)) ^ chkBBlk * (12 * (n : ℝ) ^ 2 + 20) +
        (8 * ((n : ℝ) + 1)) ^ (chkBBlk + 1) * (12 * (n : ℝ) ^ 2 + 20) *
          ((n : ℝ) + (N_tgt : ℝ) + (chkBBlk : ℝ) + 2)) *
        (2 : ℝ) ^ ((certBTau + 2 / 1000000 : ℝ) * (n : ℝ) + 200) := fun π => by
    unfold chkPatRawWork; dsimp only
    rw [unifAvg_add, unifAvg_add, unifAvg_const]
    have hScan := expected_chkPat_scan_le GS π hn hpoly (hS π) hG_ub
    have hList := expected_chkPat_list_le GS b π hn hpoly (hS π) hG_ub
    have hEval := expected_chkPat_eval_le GS b N_tgt π hn1 (hS π) hG_ub
    linarith
  calc
    ∑ π : ChkPat, unifAvg (chkPatRawWork GS b N_tgt π)
        ≤ ∑ _π : ChkPat, _ := Finset.sum_le_sum fun π _ => hπ π
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end WorkAnalysis

end Papers.subset_sum_product_0488
