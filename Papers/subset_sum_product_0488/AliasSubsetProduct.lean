module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.ZMod.Basic
public import Papers.subset_sum_product_0488.AliasCore
public import Papers.subset_sum_product_0488.AliasEngine
public import Papers.subset_sum_product_0488.AliasExtraction
public import Papers.subset_sum_product_0488.AliasSubsetSum
public import Papers.subset_sum_product_0488.BoxcarBlocks
public import Papers.subset_sum_product_0488.Deficiency
public import Papers.subset_sum_product_0488.FiniteProbSpace
public import Papers.subset_sum_product_0488.Isolation
public import Papers.subset_sum_product_0488.PrimeCollisions

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Phase 4D: Exact Subset Product Alias-Extraction Algorithm (Zero Integer Factoring)

Instantiates the Phase 4 alias-extraction engine for Worst-Case Exact Subset Product
(`prod_{i in I} a_i = t`, `0 < a_i < 2^b`, arbitrary `t <= prod_i a_i`) using BSGS discrete logs
in `(ZMod P)*` and rational-cleared `ratVal` / `multDiscrepancy` exactness filtering with ZERO
integer factoring of `a_i` or `t`:
- `spAliasAlg`, `spAliasWork` (hard-capped at `aliasWorkCap c n`)
- `spAliasAlg_sound`
- `spAlias_goodPrime_fail_prob_le` (`<= 1 / 192`)
- `spAlias_workCap_fail_prob_le` (`<= 1 / 48`, independent of which primitive root `g` is found)
- `spAlias_complete_fail_prob_le` (`<= 1 / 96`)
-/

public section

namespace Papers.subset_sum_product_0488

open scoped BigOperators

/-- Exactness predicate for Exact Subset Product Phase 4 (`ratVal * ratVal != ratTgt`,
ZERO integer factoring of `a_i` or `t`!). -/
def spIsNonzeroDisc {n : ℕ} (a : Fin n → ℕ) (t : ℕ) (F X_L X_R : Finset (Fin n)) : Bool :=
  decide (ratVal a F X_L * ratVal a F X_R ≠ ratTgt a t F)

/-- Raw Exact Subset Product Phase 4 aliases across all `T` trials, bucketed into MVV target `s`. -/
noncomputable def spAliasRawOut {n : ℕ} (a : Fin n → ℕ) (t : ℕ) (u : Fin n → Fin (12 * n))
    (P : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)}) (g : ZMod P.1) (ω : AliasCoins n)
    (s : Fin (12 * n ^ 2 + 1)) : Finset (Finset (Fin n)) :=
  let dlog : Fin n → ℕ := fun i => bsgsDlog P.1 g (a i : ZMod P.1)
  let rho : ℕ := bsgsDlog P.1 g (t : ZMod P.1)
  (Finset.univ.biUnion fun tr : Fin (aliasNumTrials n) =>
    aliasTrialOut (fun i => (dlog i : ZMod (P.1 - 1))) (rho : ZMod (P.1 - 1))
      (spIsNonzeroDisc a t) (ω tr)).filter fun I => ∑ i ∈ I, valPos (u i) = s.val

/-- Raw Exact Subset Product Phase 4 work across all `T` trials (single modular target `rho`!). -/
noncomputable def spAliasRawWork {n : ℕ} (a : Fin n → ℕ) (t : ℕ)
    (P : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)}) (g : ZMod P.1) (ω : AliasCoins n) : ℝ :=
  let dlog : Fin n → ℕ := fun i => bsgsDlog P.1 g (a i : ZMod P.1)
  let rho : ℕ := bsgsDlog P.1 g (t : ZMod P.1)
  ∑ tr : Fin (aliasNumTrials n),
    aliasTrialRawWork (fun i => (dlog i : ZMod (P.1 - 1))) (rho : ZMod (P.1 - 1))
      (spIsNonzeroDisc a t) (ω tr)

/-- Hard-capped Exact Subset Product Phase 4 alias extractor: returns `(aborted, aliasSets)`. -/
noncomputable def spAliasAlg (c : ℕ) {n : ℕ} (a : Fin n → ℕ) (t : ℕ) (u : Fin n → Fin (12 * n))
    (P : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)}) (g : ZMod P.1) (ω : AliasCoins n) :
    Bool × (Fin (12 * n ^ 2 + 1) → Finset (Finset (Fin n))) :=
  let raw := spAliasRawWork a t P g ω
  if aliasWorkCap c n < raw then (true, fun _ => ∅) else (false, spAliasRawOut a t u P g ω)

/-- Hard-capped Exact Subset Product Phase 4 work counter (bounded by `aliasWorkCap c n`). -/
noncomputable def spAliasWork (c : ℕ) {n : ℕ} (a : Fin n → ℕ) (t : ℕ)
    (P : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)}) (g : ZMod P.1) (ω : AliasCoins n) : ℝ :=
  min (spAliasRawWork a t P g ω) (aliasWorkCap c n)

lemma spAliasAlg_aborted_iff (c : ℕ) {n : ℕ} (a : Fin n → ℕ) (t : ℕ) (u : Fin n → Fin (12 * n))
    (P : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)}) (g : ZMod P.1) (ω : AliasCoins n) :
    (spAliasAlg c a t u P g ω).1 = true ↔ aliasWorkCap c n < spAliasRawWork a t P g ω := by
  unfold spAliasAlg; dsimp only; split_ifs with h <;> simp [h]

lemma spAliasAlg_out_of_not_aborted (c : ℕ) {n : ℕ} (a : Fin n → ℕ) (t : ℕ)
    (u : Fin n → Fin (12 * n)) (P : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)}) (g : ZMod P.1)
    (ω : AliasCoins n) (hno : (spAliasAlg c a t u P g ω).1 = false) :
    (spAliasAlg c a t u P g ω).2 = spAliasRawOut a t u P g ω := by
  have hncap : ¬ aliasWorkCap c n < spAliasRawWork a t P g ω := by
    intro hlt; have := (spAliasAlg_aborted_iff c a t u P g ω).mpr hlt; rw [hno] at this; cases this
  unfold spAliasAlg; simp [hncap]

lemma spAliasRawWork_nonneg {n : ℕ} (a : Fin n → ℕ) (t : ℕ)
    (P : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)}) (g : ZMod P.1) (ω : AliasCoins n) :
    0 ≤ spAliasRawWork a t P g ω :=
  Finset.sum_nonneg fun _ _ => aliasTrialRawWork_nonneg _ _ _ _

lemma spAliasWork_nonneg (c : ℕ) {n : ℕ} (a : Fin n → ℕ) (t : ℕ)
    (P : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)}) (g : ZMod P.1) (ω : AliasCoins n) :
    0 ≤ spAliasWork c a t P g ω :=
  le_min (spAliasRawWork_nonneg a t P g ω) (aliasWorkCap_nonneg c n)

lemma spAliasWork_le_cap (c : ℕ) {n : ℕ} (a : Fin n → ℕ) (t : ℕ)
    (P : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)}) (g : ZMod P.1) (ω : AliasCoins n) :
    spAliasWork c a t P g ω ≤ aliasWorkCap c n :=
  min_le_right _ _

/-- Total cancellation cost across all MVV targets `s` emitted by `spAliasAlg` is deterministically
bounded by `aliasWorkCap c n` (since buckets `s` partition the emitted alias union). -/
lemma spAliasAlg_card_sum_le_cap (c : ℕ) {n : ℕ} (a : Fin n → ℕ) (t : ℕ)
    (u : Fin n → Fin (12 * n)) (P : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)}) (g : ZMod P.1)
    (ω : AliasCoins n) :
    ∑ s : Fin (12 * n ^ 2 + 1),
      ((n : ℝ) + 1) * (((spAliasAlg c a t u P g ω).2 s).card : ℝ) ≤ aliasWorkCap c n := by
  classical
  unfold spAliasAlg
  dsimp only
  split_ifs with hcap
  · simp [aliasWorkCap_nonneg c n]
  · push Not at hcap
    set U := Finset.univ.biUnion fun tr : Fin (aliasNumTrials n) =>
      aliasTrialOut (fun i => (bsgsDlog P.1 g (a i : ZMod P.1) : ZMod (P.1 - 1)))
        (bsgsDlog P.1 g (t : ZMod P.1) : ZMod (P.1 - 1)) (spIsNonzeroDisc a t) (ω tr)
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (12 * n ^ 2 + 1)))
        (fun s => spAliasRawOut a t u P g ω s) := fun s₁ _ s₂ _ hne =>
      Finset.disjoint_left.mpr fun I h1 h2 => by
        have hv1 := (Finset.mem_filter.mp h1).2
        have hv2 := (Finset.mem_filter.mp h2).2
        exact hne (Fin.ext (hv1.symm.trans hv2))
    have hsum_card : ∑ s : Fin (12 * n ^ 2 + 1), (spAliasRawOut a t u P g ω s).card ≤ U.card := by
      rw [← Finset.card_biUnion hdisj]
      refine Finset.card_le_card fun I hI => ?_
      rcases Finset.mem_biUnion.mp hI with ⟨s, _, hs⟩
      exact (Finset.mem_filter.mp hs).1
    have hU_card : U.card ≤ ∑ tr : Fin (aliasNumTrials n),
        (aliasTrialOut (fun i => (bsgsDlog P.1 g (a i : ZMod P.1) : ZMod (P.1 - 1)))
          (bsgsDlog P.1 g (t : ZMod P.1) : ZMod (P.1 - 1)) (spIsNonzeroDisc a t) (ω tr)).card :=
      Finset.card_biUnion_le
    have hR : ∑ s : Fin (12 * n ^ 2 + 1),
          ((n : ℝ) + 1) * ((spAliasRawOut a t u P g ω s).card : ℝ) ≤
        ∑ tr : Fin (aliasNumTrials n),
          ((n : ℝ) + 1) *
            ((aliasTrialOut (fun i => (bsgsDlog P.1 g (a i : ZMod P.1) : ZMod (P.1 - 1)))
              (bsgsDlog P.1 g (t : ZMod P.1) : ZMod (P.1 - 1))
              (spIsNonzeroDisc a t) (ω tr)).card : ℝ) := by
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact_mod_cast (hsum_card.trans hU_card)
    exact (hR.trans (Finset.sum_le_sum fun tr _ => aliasTrialOut_card_mul_le_rawWork _ _ _ _)).trans
      hcap

private lemma sp_mod_match_dvd_multDiscrepancy {n P : ℕ} [Fact P.Prime]
    (a : Fin n → ℕ) (t : ℕ) (F X_L X_R : Finset (Fin n))
    (g : ZMod P) (hg : g ≠ 0) (dlog : Fin n → ℕ) (rho : ℕ)
    (hdlog : ∀ i, g ^ dlog i = (a i : ZMod P)) (hrho : g ^ rho = (t : ZMod P))
    (hmod : modValF (fun i => (dlog i : ZMod (P - 1))) F X_L +
        modValF (fun i => (dlog i : ZMod (P - 1))) F X_R =
      tgtModF (fun i => (dlog i : ZMod (P - 1))) (rho : ZMod (P - 1)) F) :
    (P : ℤ) ∣ multDiscrepancy a t F
      (fun i => (if i ∈ X_L then 1 else 0) + (if i ∈ X_R then 1 else 0)) := by
  let μ : Fin n → ℕ := fun i => (if i ∈ X_L then 1 else 0) + (if i ∈ X_R then 1 else 0)
  have hμ : ∀ i, μ i ≤ 2 := fun i => by dsimp only [μ]; split_ifs <;> omega
  refine multDiscrepancy_dvd_of_dlog_eq a t F hμ g hg dlog rho hdlog hrho ?_
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  have hsplit : ∀ S : Finset (Fin n),
      (∑ i ∈ S, if i ∈ F then -(dlog i : ZMod (P - 1)) else (dlog i : ZMod (P - 1))) =
      ∑ i : Fin n, (if i ∈ S then (1 : ZMod (P - 1)) else 0) *
        (if i ∈ F then -(dlog i : ZMod (P - 1)) else (dlog i : ZMod (P - 1))) := fun S => by
    have h1 : (∑ i : Fin n, (if i ∈ S then (1 : ZMod (P - 1)) else 0) *
          (if i ∈ F then -(dlog i : ZMod (P - 1)) else (dlog i : ZMod (P - 1)))) =
        ∑ i : Fin n, if i ∈ S then
          (if i ∈ F then -(dlog i : ZMod (P - 1)) else (dlog i : ZMod (P - 1))) else 0 :=
      Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
    rw [h1, ← Finset.sum_filter]
    have hfilt : Finset.univ.filter (· ∈ S) = S := by ext i; simp
    rw [hfilt]
  have hLHS : ∑ i : Fin n,
        (if i ∈ F then -(((if i ∈ X_L then (1 : ZMod (P - 1)) else 0) +
          if i ∈ X_R then 1 else 0))
        else ((if i ∈ X_L then (1 : ZMod (P - 1)) else 0) +
          if i ∈ X_R then 1 else 0)) * (dlog i : ZMod (P - 1)) =
      modValF (fun i => (dlog i : ZMod (P - 1))) F X_L +
      modValF (fun i => (dlog i : ZMod (P - 1))) F X_R := by
    rw [modValF_eq_sum_ite, modValF_eq_sum_ite, hsplit X_L, hsplit X_R, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hiF : i ∈ F <;> by_cases hiL : i ∈ X_L <;> by_cases hiR : i ∈ X_R <;>
      simp [hiF, hiL, hiR] <;> ring
  have hRHS : (rho : ZMod (P - 1)) - ∑ i ∈ F, (dlog i : ZMod (P - 1)) =
      tgtModF (fun i => (dlog i : ZMod (P - 1))) (rho : ZMod (P - 1)) F := by
    rw [tgtModF_def]
  rw [hLHS, hRHS, hmod]

/-- **Soundness of Exact Subset Product Phase 4 (`spAliasAlg_sound`):** if not aborted, every
emitted `I` has discrete-log sum `rho (mod P - 1)`, MVV weight `s`, and `prod_{i in I} a_i != t`. -/
theorem spAliasAlg_sound (c : ℕ) {n : ℕ} (a : Fin n → ℕ) (hapos : ∀ i, 0 < a i) (t : ℕ)
    (u : Fin n → Fin (12 * n)) (P : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)}) (g : ZMod P.1)
    (ω : AliasCoins n) (hno : (spAliasAlg c a t u P g ω).1 = false) (s : Fin (12 * n ^ 2 + 1))
    {I : Finset (Fin n)} (hI : I ∈ (spAliasAlg c a t u P g ω).2 s) :
    ∑ i ∈ I, (bsgsDlog P.1 g (a i : ZMod P.1) : ZMod (P.1 - 1)) =
      (bsgsDlog P.1 g (t : ZMod P.1) : ZMod (P.1 - 1)) ∧
    ∑ i ∈ I, valPos (u i) = s.val ∧
    ∏ i ∈ I, a i ≠ t := by
  classical
  rw [spAliasAlg_out_of_not_aborted c a t u P g ω hno] at hI
  unfold spAliasRawOut at hI
  rcases Finset.mem_filter.mp hI with ⟨hbi, hsu⟩
  rcases Finset.mem_biUnion.mp hbi with ⟨tr, _, htr⟩
  obtain ⟨hmod, X_L, X_R, hdisj, hsymm, hnz⟩ := aliasTrialOut_sound _ _ _ _ htr
  refine ⟨hmod, hsu, ?_⟩
  unfold spIsNonzeroDisc at hnz
  rw [decide_eq_true_eq] at hnz
  have hmd_ne : multDiscrepancy a t (aliasFlipSet (ω tr).2.1)
      (fun i => (if i ∈ X_L then 1 else 0) + (if i ∈ X_R then 1 else 0)) ≠ 0 :=
    mt (multDiscrepancy_eq_zero_iff_ratProd hapos t _ X_L X_R).mpr hnz
  have hμ_eq : (fun i => (if i ∈ X_L then 1 else 0) + (if i ∈ X_R then 1 else 0)) =
      fun i => if i ∈ X_L ∪ X_R then 1 else 0 := funext fun i => by
    by_cases h1 : i ∈ X_L <;> by_cases h2 : i ∈ X_R
    · exact absurd h2 (Finset.disjoint_left.mp hdisj h1)
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  rw [hμ_eq] at hmd_ne
  rw [← hsymm]
  exact mt (multDiscrepancy_eq_zero_iff_symmDiff hapos t _ _).mpr hmd_ne

/-- **Good-Prime Predicate for Exact Subset Product Phase 4:**
`P` divides neither any `a_i` nor `t`, and divides no nonzero `multSparseDisc a v` on
`sparsePairs n (aliasS0 n)`. -/
def spGoodPrime {n : ℕ} (a : Fin n → ℕ) (t : ℕ)
    (P : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)}) : Prop :=
  (∀ i : Fin n, ¬ P.1 ∣ a i) ∧ ¬ P.1 ∣ t ∧
  ∀ v ∈ sparsePairs n (aliasS0 n), multSparseDisc a v ≠ 0 → ¬ (P.1 : ℤ) ∣ multSparseDisc a v

lemma spGoodPrime_iff {n : ℕ} (a : Fin n → ℕ) (t : ℕ)
    (P : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)}) :
    spGoodPrime a t P ↔
      (∀ i : Fin n, ¬ P.1 ∣ a i) ∧ ¬ P.1 ∣ t ∧
      ∀ v ∈ sparsePairs n (aliasS0 n), multSparseDisc a v ≠ 0 → ¬ (P.1 : ℤ) ∣ multSparseDisc a v :=
  Iff.rfl

/-- **Exact Subset Product Good-Prime Failure Probability (`<= 1 / 192`):**
Union bound of non-divisibility of `a_0, ..., a_{n-1}, t` (`<= 1 / 384`) and Sharpened Lemma 5.2
on `multSparseDisc a` (`<= 1 / 384`). -/
theorem spAlias_goodPrime_fail_prob_le (c : ℕ) :
    ∃ n₀ : ℕ, 40 ≤ n₀ ∧ ∀ {n b : ℕ}, n₀ ≤ n → b ≤ n ^ c →
      ∀ (a : Fin n → ℕ), (∀ i, 0 < a i) → (∀ i, a i < 2 ^ b) →
      ∀ (t : ℕ), 1 ≤ t → t ≤ ∏ i : Fin n, a i →
      unifProb (fun P : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)} => ¬ spGoodPrime a t P) ≤
        1 / 192 := by
  obtain ⟨n₁, hn₁_40, hn₁⟩ := prime_good_sparse_fail_prob_le c
  obtain ⟨n₂, hn₂⟩ := poly_mul_neg_two_rpow_eventually_le
    (312 : ℝ) (c + 3) (by norm_num) (by norm_num : (0 : ℝ) < 51759 / 100000)
    (by norm_num : (0 : ℝ) < 1 / 384)
  refine ⟨max n₁ n₂, le_trans hn₁_40 (le_max_left _ _), fun {n b} hn hb a hapos ha t ht1 ht => ?_⟩
  classical
  have hn_n1 : n₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn_n2 : n₂ ≤ n := le_trans (le_max_right _ _) hn
  have hn40 : 40 ≤ n := le_trans hn₁_40 hn_n1
  have hLp14 : 14 ≤ aliasLp n := aliasLp_ge_14 n
  have hprod_lt : ∏ i : Fin n, a i < 2 ^ aliasBitBound c n := by
    have h1 : ∏ i : Fin n, a i ≤ 2 ^ (n * b) := by
      calc ∏ i : Fin n, a i ≤ ∏ _i : Fin n, 2 ^ b := Finset.prod_le_prod fun i _ => (ha i).le
        _ = 2 ^ (n * b) := by simp [← pow_mul, mul_comm]
    refine lt_of_le_of_lt h1 (Nat.pow_lt_pow_right (by norm_num) ?_)
    rw [aliasBitBound_def]; nlinarith
  have hB_sparse : ∀ v ∈ sparsePairs n (aliasS0 n), multSparseDisc a v ≠ 0 →
      (multSparseDisc a v).natAbs < 2 ^ aliasBitBound c n := fun v _ _ => by
    have hsub_le : ∀ S : Finset (Fin n), ∏ i ∈ S, a i ≤ ∏ i : Fin n, a i := fun S =>
      Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ S) fun i _ _ => hapos i
    have h1 := lt_of_le_of_lt (hsub_le v.1) hprod_lt
    have h2 := lt_of_le_of_lt (hsub_le v.2) hprod_lt
    rw [multSparseDisc_def]; omega
  have hsplit : unifProb
      (fun P : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)} => ¬ spGoodPrime a t P) ≤
      unifProb (fun P : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)} =>
        (∃ i : Fin n, P.1 ∣ a i) ∨ P.1 ∣ t) +
      unifProb (fun P : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)} =>
        ∃ v ∈ sparsePairs n (aliasS0 n),
          multSparseDisc a v ≠ 0 ∧ (P.1 : ℤ) ∣ multSparseDisc a v) := by
    refine (unifProb_mono fun P hng => ?_).trans (unifProb_or_le _ _)
    unfold spGoodPrime at hng; push Not at hng
    by_cases h1 : (∃ i : Fin n, P.1 ∣ a i) ∨ P.1 ∣ t
    · exact Or.inl h1
    · push Not at h1
      exact Or.inr (hng h1.1 h1.2)
  have hpart2 : unifProb (fun P : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)} =>
      ∃ v ∈ sparsePairs n (aliasS0 n), multSparseDisc a v ≠ 0 ∧ (P.1 : ℤ) ∣ multSparseDisc a v) ≤
      1 / 384 := hn₁ n hn_n1 (multSparseDisc a) hB_sparse
  have hpart1 : unifProb (fun P : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)} =>
      (∃ i : Fin n, P.1 ∣ a i) ∨ P.1 ∣ t) ≤ 1 / 384 := by
    have h1 : unifProb (fun P : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)} =>
        (∃ i : Fin n, P.1 ∣ a i) ∨ P.1 ∣ t) ≤
        (∑ i : Fin n, unifProb (fun P : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)} => P.1 ∣ a i)) +
        unifProb (fun P : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)} => P.1 ∣ t) :=
      (unifProb_or_le _ _).trans (add_le_add (unifProb_exists_le _) le_rfl)
    have hai_bd : ∀ i : Fin n,
        unifProb (fun P : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)} => P.1 ∣ a i) ≤
        6 * (aliasBitBound c n : ℝ) * (aliasLp n : ℝ) / (2 : ℝ) ^ aliasLp n := fun i => by
      have hne : (a i : ℤ) ≠ 0 := by have := hapos i; omega
      have hlt : (a i : ℤ).natAbs < 2 ^ aliasBitBound c n := by
        rw [Int.natAbs_natCast]
        have h1' : a i ≤ ∏ j : Fin n, a j :=
          Finset.single_le_prod (fun j _ => hapos j) (Finset.mem_univ i)
        exact lt_of_le_of_lt h1' hprod_lt
      exact (unifProb_mono fun P h => Int.ofNat_dvd.mpr h).trans
        (unifProb_dyadicPrime_dvd_le hLp14 hne hlt)
    have ht_bd : unifProb (fun P : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)} => P.1 ∣ t) ≤
        6 * (aliasBitBound c n : ℝ) * (aliasLp n : ℝ) / (2 : ℝ) ^ aliasLp n := by
      have hne : (t : ℤ) ≠ 0 := by omega
      have hlt : (t : ℤ).natAbs < 2 ^ aliasBitBound c n := by
        rw [Int.natAbs_natCast]; exact lt_of_le_of_lt ht hprod_lt
      exact (unifProb_mono fun P h => Int.ofNat_dvd.mpr h).trans
        (unifProb_dyadicPrime_dvd_le hLp14 hne hlt)
    have hsum_bd : (∑ i : Fin n, unifProb (fun P : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)} =>
          P.1 ∣ a i)) +
        unifProb (fun P : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)} => P.1 ∣ t) ≤
        ((n : ℝ) + 1) * (6 * (aliasBitBound c n : ℝ) * (aliasLp n : ℝ) / (2 : ℝ) ^ aliasLp n) := by
      have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => hai_bd i
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
      linarith
    refine h1.trans (hsum_bd.trans ?_)
    have hn40_R : (40 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn40
    have hLp_b := aliasLp_bounds hn40
    have hB_le : (aliasBitBound c n : ℝ) ≤ 13 * (n : ℝ) ^ (c + 1) :=
      aliasBitBound_le_mul c (by omega)
    have h2Lp : (1 : ℝ) / (2 : ℝ) ^ aliasLp n ≤
        2 * (2 : ℝ) ^ (-(51759 / 100000 : ℝ) * (n : ℝ)) := by
      rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      have h2 : (2 : ℝ) * (2 : ℝ) ^ (-(51759 / 100000 : ℝ) * (n : ℝ)) =
          (2 : ℝ) ^ (1 + -(51759 / 100000 : ℝ) * (n : ℝ)) := by
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
      rw [h2]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hLp_b.1])
    have hpoly : ((n : ℝ) + 1) * (6 * (aliasBitBound c n : ℝ) * (aliasLp n : ℝ)) ≤
        156 * (n : ℝ) ^ (c + 3) := by
      have hn1_le : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
      have hLp_le : (aliasLp n : ℝ) ≤ (n : ℝ) := by linarith [hLp_b.2]
      have h1' : (aliasBitBound c n : ℝ) * (aliasLp n : ℝ) ≤ 13 * (n : ℝ) ^ (c + 2) := by
        have h := mul_le_mul hB_le hLp_le (Nat.cast_nonneg _) (by positivity)
        have hp : (n : ℝ) ^ (c + 1) * (n : ℝ) = (n : ℝ) ^ (c + 2) := (pow_succ _ _).symm
        linarith
      have h2' := mul_le_mul hn1_le (show 6 * ((aliasBitBound c n : ℝ) * (aliasLp n : ℝ)) ≤
        6 * (13 * (n : ℝ) ^ (c + 2)) by linarith) (by positivity) (by positivity)
      have hp3 : (n : ℝ) * (n : ℝ) ^ (c + 2) = (n : ℝ) ^ (c + 3) := by ring
      linarith [show (2 * (n : ℝ)) * (6 * (13 * (n : ℝ) ^ (c + 2))) = 156 * (n : ℝ) ^ (c + 3) by
        rw [← hp3]; ring]
    calc
      ((n : ℝ) + 1) * (6 * (aliasBitBound c n : ℝ) * (aliasLp n : ℝ) / (2 : ℝ) ^ aliasLp n)
          = (((n : ℝ) + 1) * (6 * (aliasBitBound c n : ℝ) * (aliasLp n : ℝ))) *
            (1 / (2 : ℝ) ^ aliasLp n) := by ring
      _ ≤ (156 * (n : ℝ) ^ (c + 3)) * (2 * (2 : ℝ) ^ (-(51759 / 100000 : ℝ) * (n : ℝ))) :=
            mul_le_mul hpoly h2Lp (by positivity) (by positivity)
      _ = 312 * (n : ℝ) ^ (c + 3) * (2 : ℝ) ^ (-(51759 / 100000 : ℝ) * (n : ℝ)) := by ring
      _ ≤ 1 / 384 := hn₂ n hn_n2
  linarith

private noncomputable def spTrialWorkOpt {n : ℕ} (a : Fin n → ℕ) (t : ℕ)
    (gOf : ∀ P : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)}, Option (ZMod P.1))
    (P : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)}) (tc : AliasTrialCoin n) : ℝ :=
  match gOf P with
  | none => 0
  | some g =>
    aliasTrialRawWork (fun i => (bsgsDlog P.1 g (a i : ZMod P.1) : ZMod (P.1 - 1)))
      (bsgsDlog P.1 g (t : ZMod P.1) : ZMod (P.1 - 1)) (spIsNonzeroDisc a t) tc

private lemma spAlias_single_trial_rIdx_P_avg_le (c : ℕ) {n b : ℕ} (hn : 500 ≤ n) (hb : b ≤ n ^ c)
    (a : Fin n → ℕ) (hapos : ∀ i, 0 < a i) (ha : ∀ i, a i < 2 ^ b)
    (t : ℕ) (ht : t ≤ ∏ i : Fin n, a i)
    (gOf : ∀ P : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)}, Option (ZMod P.1))
    (hgOf : ∀ P g, gOf P = some g →
      isPrimRoot P.1 g = true ∧ (∀ i, ¬ P.1 ∣ a i) ∧ ¬ P.1 ∣ t)
    (σ : Equiv.Perm (Fin n)) (f : Fin n → Bool) (q : {q : ℕ // q ∈ dyadicPrimePool (aliasLq n)}) :
    unifAvg (fun Pr : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)} ×
        Fin (dyadicPrimeProd (aliasLq n)) =>
      spTrialWorkOpt a t gOf Pr.1 (σ, f, q, Pr.2)) ≤
    aliasTrialBuildListBound n +
      ((aliasS0 n : ℝ) + 1) * ((n : ℝ) + 1) * (2 / (2 : ℝ) ^ aliasLq n) *
        (2 : ℝ) ^ (((n - aliasM n : ℕ) : ℝ) +
          2 * (aliasM n : ℝ) * binEntropy2 ((14 / 37 : ℝ) / 2)) *
        (6 * (aliasBitBound c n : ℝ) * (aliasLp n : ℝ) / (2 : ℝ) ^ aliasLp n) := by
  classical
  rw [unifAvg_prod (fun (P : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)})
      (rIdx : Fin (dyadicPrimeProd (aliasLq n))) => spTrialWorkOpt a t gOf P (σ, f, q, rIdx))]
  let discOf : Finset (Fin n) × Finset (Fin n) → ℤ := fun pr =>
    multDiscrepancy a t (aliasFlipSet f)
      (fun i => (if i ∈ pr.1 then 1 else 0) + (if i ∈ pr.2 then 1 else 0))
  have hP_pt : ∀ P : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)},
      unifAvg (fun rIdx : Fin (dyadicPrimeProd (aliasLq n)) =>
        spTrialWorkOpt a t gOf P (σ, f, q, rIdx)) ≤
      aliasTrialBuildListBound n +
      ((n : ℝ) + 1) * (2 / (2 : ℝ) ^ aliasLq n) *
        ∑ k : Fin (aliasS0 n + 1),
          (((aliasDomainL n σ k ×ˢ aliasDomainR n σ k).filter fun pr =>
            discOf pr ≠ 0 ∧ (P.1 : ℤ) ∣ discOf pr).card : ℝ) := fun P => by
    unfold spTrialWorkOpt
    cases hg : gOf P with
    | none =>
      let _ : Nonempty (Fin (dyadicPrimeProd (aliasLq n))) :=
        ⟨⟨0, dyadicPrimeProd_pos (aliasLq n)⟩⟩
      rw [unifAvg_const]
      exact add_nonneg (aliasTrialBuildListBound_nonneg n) (by positivity)
    | some g =>
      obtain ⟨hpr, hndvd_a, hndvd_t⟩ := hgOf P g hg
      have hg_ne : g ≠ 0 := ((isPrimRoot_iff_orderOf (P := P.1) g).mp hpr).1
      have hdlog_spec : ∀ i, g ^ bsgsDlog P.1 g (a i : ZMod P.1) = (a i : ZMod P.1) := fun i =>
        (bsgsDlog_spec hpr (by
          intro hz
          exact hndvd_a i ((ZMod.natCast_eq_zero_iff (a i) P.1).mp hz))).1
      have hrho_spec : g ^ bsgsDlog P.1 g (t : ZMod P.1) = (t : ZMod P.1) :=
        (bsgsDlog_spec hpr (by
          intro hz
          exact hndvd_t ((ZMod.natCast_eq_zero_iff t P.1).mp hz))).1
      refine (expected_aliasTrialRawWork_rIdx_le hn _ _ _ σ f q).trans ?_
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_)
        (by positivity))
      refine Nat.cast_le.mpr (Finset.card_le_card fun pr hpr_mem => ?_)
      rcases Finset.mem_filter.mp hpr_mem with ⟨hdom, hmod, hnz⟩
      unfold spIsNonzeroDisc at hnz; rw [decide_eq_true_eq] at hnz
      have hdisc_ne : discOf pr ≠ 0 :=
        mt (multDiscrepancy_eq_zero_iff_ratProd hapos t _ pr.1 pr.2).mpr hnz
      exact Finset.mem_filter.mpr ⟨hdom, hdisc_ne,
        sp_mod_match_dvd_multDiscrepancy a t _ pr.1 pr.2 g hg_ne _ _ hdlog_spec hrho_spec hmod⟩
  refine (unifAvg_le_of_pointwise hP_pt).trans ?_
  rw [unifAvg_add, unifAvg_const, unifAvg_mul_left, unifAvg_sum]
  refine add_le_add le_rfl ?_
  have hk_P : ∀ k : Fin (aliasS0 n + 1),
      unifAvg (fun P : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)} =>
        (((aliasDomainL n σ k ×ˢ aliasDomainR n σ k).filter fun pr =>
          discOf pr ≠ 0 ∧ (P.1 : ℤ) ∣ discOf pr).card : ℝ)) ≤
      (2 : ℝ) ^ (((n - aliasM n : ℕ) : ℝ) +
        2 * (aliasM n : ℝ) * binEntropy2 ((14 / 37 : ℝ) / 2)) *
        (6 * (aliasBitBound c n : ℝ) * (aliasLp n : ℝ) / (2 : ℝ) ^ aliasLp n) := fun k => by
    refine (expected_prime_div_pairs_le (B := aliasBitBound c n) (aliasLp_ge_14 n) _ discOf
        (fun pr _ _ => ?_)).trans ?_
    · have hμ : ∀ i,
          (if i ∈ pr.1 then 1 else 0) + (if i ∈ pr.2 then 1 else 0) ≤ 2 := fun i => by
        split_ifs <;> omega
      refine lt_of_lt_of_le (multDiscrepancy_natAbs_lt_of_le_prod ha ht _ hμ)
        (Nat.pow_le_pow_right (by norm_num) ?_)
      rw [aliasBitBound_def]; nlinarith
    · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [Finset.card_product, Nat.cast_mul, card_aliasDomainL, card_aliasDomainR]
      push_cast
      have hsz := (aliasSplitNL_size_bounds (by omega : 20 ≤ n)
        (Nat.lt_succ_iff.mp k.isLt)).2.2.2.2
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
      exact hsz
  have hsum_P := Finset.sum_le_sum (s := Finset.univ) fun k _ => hk_P k
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_P
  have hmul_P := mul_le_mul_of_nonneg_left hsum_P
    (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) * (2 / (2 : ℝ) ^ aliasLq n))
  refine hmul_P.trans_eq ?_
  push_cast; ring

/-- **Exact Subset Product Phase 4 Work-Cap Failure Probability (`<= 1 / 48`):**
Works for ANY choice function `gOf : ∀ P, Option (ZMod P.1)` returning a valid primitive root
(when `P` divides no `a_i` or `t`), completely independent of which primitive root is found and
with ZERO integer factoring of `a_i` or `t`! -/
theorem spAlias_workCap_fail_prob_le (c : ℕ) {n b : ℕ} (hn : 500 ≤ n) (hb : b ≤ n ^ c)
    (a : Fin n → ℕ) (hapos : ∀ i, 0 < a i) (ha : ∀ i, a i < 2 ^ b)
    (t : ℕ) (ht : t ≤ ∏ i : Fin n, a i)
    (gOf : ∀ P : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)}, Option (ZMod P.1))
    (hgOf : ∀ P g, gOf P = some g →
      isPrimRoot P.1 g = true ∧ (∀ i, ¬ P.1 ∣ a i) ∧ ¬ P.1 ∣ t) :
    unifProb (fun p : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)} × AliasCoins n =>
      aliasWorkCap c n <
        match gOf p.1 with | none => 0 | some g => spAliasRawWork a t p.1 g p.2) ≤ 1 / 48 := by
  classical
  let workFn : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)} × AliasCoins n → ℝ := fun p =>
    match gOf p.1 with | none => 0 | some g => spAliasRawWork a t p.1 g p.2
  have hnn : ∀ p, 0 ≤ workFn p := fun p => by
    dsimp only [workFn]
    cases hg : gOf p.1 with
    | none => exact le_rfl
    | some g => exact spAliasRawWork_nonneg a t p.1 g p.2
  have hmark := unifProb_markov hnn (aliasWorkCap_pos c n)
  refine (unifProb_mono fun _ h => le_of_lt h).trans (hmark.trans ?_)
  have hexp_le : unifAvg workFn ≤ aliasWorkExpBound c n := by
    have hsum_rew : workFn = fun p =>
        ∑ tr : Fin (aliasNumTrials n), spTrialWorkOpt a t gOf p.1 (p.2 tr) :=
      funext fun p => by
        dsimp only [workFn]; unfold spTrialWorkOpt
        cases hg : gOf p.1 with
        | none => simp
        | some g => rfl
    rw [hsum_rew, unifAvg_sum]
    have htr_le : ∀ tr : Fin (aliasNumTrials n),
        unifAvg (fun p : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)} × AliasCoins n =>
          spTrialWorkOpt a t gOf p.1 (p.2 tr)) ≤
        aliasTrialBuildListBound n +
        ((aliasS0 n : ℝ) + 1) * ((n : ℝ) + 1) * (2 / (2 : ℝ) ^ aliasLq n) *
          (2 : ℝ) ^ (((n - aliasM n : ℕ) : ℝ) +
            2 * (aliasM n : ℝ) * binEntropy2 ((14 / 37 : ℝ) / 2)) *
          (6 * (aliasBitBound c n : ℝ) * (aliasLp n : ℝ) / (2 : ℝ) ^ aliasLp n) := fun tr => by
      rw [unifAvg_prod (fun P (ω : AliasCoins n) => spTrialWorkOpt a t gOf P (ω tr))]
      have hmarg : ∀ P : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)},
          unifAvg (fun ω : AliasCoins n => spTrialWorkOpt a t gOf P (ω tr)) =
          unifAvg (fun tc : AliasTrialCoin n => spTrialWorkOpt a t gOf P tc) := fun P => by
        let eTr : AliasCoins n ≃
            AliasTrialCoin n × ({j : Fin (aliasNumTrials n) // j ≠ tr} → AliasTrialCoin n) :=
          Equiv.piSplitAt tr (fun _ => AliasTrialCoin n)
        rw [← unifAvg_equiv eTr.symm]
        have hfst : ∀ p : AliasTrialCoin n ×
            ({j : Fin (aliasNumTrials n) // j ≠ tr} → AliasTrialCoin n),
            eTr.symm p tr = p.1 := fun p => by simp [eTr]
        simp_rw [hfst]
        rw [unifAvg_prod (fun tc _ => spTrialWorkOpt a t gOf P tc)]
        simp_rw [unifAvg_const]
      simp_rw [hmarg]
      rw [← unifAvg_prod (spTrialWorkOpt a t gOf)]
      let eSplit : ({p : ℕ // p ∈ dyadicPrimePool (aliasLp n)} × AliasTrialCoin n) ≃
          (Equiv.Perm (Fin n) × (Fin n → Bool) × {q : ℕ // q ∈ dyadicPrimePool (aliasLq n)}) ×
          ({p : ℕ // p ∈ dyadicPrimePool (aliasLp n)} × Fin (dyadicPrimeProd (aliasLq n))) :=
        { toFun := fun x => ((x.2.1, x.2.2.1, x.2.2.2.1), (x.1, x.2.2.2.2))
          invFun := fun y => (y.2.1, (y.1.1, y.1.2.1, y.1.2.2, y.2.2))
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← unifAvg_equiv eSplit.symm]
      change unifAvg (fun y : (Equiv.Perm (Fin n) × (Fin n → Bool) ×
          {q : ℕ // q ∈ dyadicPrimePool (aliasLq n)}) ×
          ({p : ℕ // p ∈ dyadicPrimePool (aliasLp n)} × Fin (dyadicPrimeProd (aliasLq n))) =>
        spTrialWorkOpt a t gOf y.2.1 (y.1.1, y.1.2.1, y.1.2.2, y.2.2)) ≤ _
      rw [unifAvg_prod (fun (sfq : Equiv.Perm (Fin n) × (Fin n → Bool) ×
          {q : ℕ // q ∈ dyadicPrimePool (aliasLq n)})
        (Pr : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)} × Fin (dyadicPrimeProd (aliasLq n))) =>
        spTrialWorkOpt a t gOf Pr.1 (sfq.1, sfq.2.1, sfq.2.2, Pr.2))]
      exact (unifAvg_le_of_pointwise fun ⟨σ, f, q⟩ =>
        spAlias_single_trial_rIdx_P_avg_le c hn hb a hapos ha t ht gOf hgOf σ f q).trans
          (unifAvg_const _).le
    refine (Finset.sum_le_sum fun tr _ => htr_le tr).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [aliasWorkExpBound_def]
    have h1_le : (1 : ℝ) ≤ 12 * (n : ℝ) ^ 2 + 1 := by nlinarith [sq_nonneg (n : ℝ)]
    have hinner_nn : (0 : ℝ) ≤ (aliasNumTrials n : ℝ) * (
        aliasTrialBuildListBound n +
        ((aliasS0 n : ℝ) + 1) * ((n : ℝ) + 1) * (2 / (2 : ℝ) ^ aliasLq n) *
          (2 : ℝ) ^ (((n - aliasM n : ℕ) : ℝ) +
            2 * (aliasM n : ℝ) * binEntropy2 ((14 / 37 : ℝ) / 2)) *
          (6 * (aliasBitBound c n : ℝ) * (aliasLp n : ℝ) / (2 : ℝ) ^ aliasLp n)) :=
      mul_nonneg (Nat.cast_nonneg _)
        (add_nonneg (aliasTrialBuildListBound_nonneg n) (by positivity))
    nlinarith
  have hcap_nn : 0 ≤ aliasWorkCap c n := aliasWorkCap_nonneg c n
  rw [aliasWorkCap_def] at hcap_nn ⊢
  have hdiv : unifAvg workFn / (48 * aliasWorkExpBound c n) ≤
      aliasWorkExpBound c n / (48 * aliasWorkExpBound c n) :=
    div_le_div_of_nonneg_right hexp_le hcap_nn
  have hsimp : aliasWorkExpBound c n / (48 * aliasWorkExpBound c n) = 1 / 48 := by
    have hne : aliasWorkExpBound c n ≠ 0 := (aliasWorkExpBound_pos c n).ne'
    field_simp [hne]
  linarith

/-- **Exact Subset Product Phase 4 Completeness (`<= 1 / 96`):**
Conditioned on `spGoodPrime a t P`, a valid primitive root `g`, and low half-deficiency of `a`,
the probability over `AliasCoins n` that ANY alias in ANY bucket `s` is missed is at most
`1 / 96`. -/
theorem spAlias_complete_fail_prob_le :
    ∃ n₀ : ℕ, 20000 ≤ n₀ ∧ ∀ {n : ℕ}, n₀ ≤ n →
      ∀ (a : Fin n → ℕ), (∀ i, 0 < a i) → ∀ (t : ℕ) (u : Fin n → Fin (12 * n))
        (P : {p : ℕ // p ∈ dyadicPrimePool (aliasLp n)}) (g : ZMod P.1),
      spGoodPrime a t P → isPrimRoot P.1 g = true →
      permMean (fun σ => multiplicativeDeficiency a (permPrefix (n / 2) σ)) ≤
        (11175 / 1000000 : ℝ) * (n : ℝ) →
      unifProb (fun ω : AliasCoins n =>
        ∃ s : Fin (12 * n ^ 2 + 1), ∃ I : Finset (Fin n),
          ∑ i ∈ I, (bsgsDlog P.1 g (a i : ZMod P.1) : ZMod (P.1 - 1)) =
            (bsgsDlog P.1 g (t : ZMod P.1) : ZMod (P.1 - 1)) ∧
          ∑ i ∈ I, valPos (u i) = s.val ∧
          ∏ i ∈ I, a i ≠ t ∧
          I ∉ spAliasRawOut a t u P g ω s) ≤ 1 / 96 := by
  obtain ⟨n₁, hn₁_20k, hn₁⟩ := alias_completeness_threshold
  refine ⟨n₁, hn₁_20k, fun {n} hn a hapos t u P g hGP hpr hlow => ?_⟩
  classical
  obtain ⟨hEnt, hGap⟩ := hn₁ n hn
  have hn20k : 20000 ≤ n := le_trans hn₁_20k hn
  have hMG : P.1 - 1 ≤ 2 ^ n := by
    have hPb := (dyadicPrimePool_bounds (aliasLp_ge_14 n) P.2).2.1
    have hLp := (aliasLp_bounds (by omega : 40 ≤ n)).2
    have hle : aliasLp n + 1 ≤ n := by
      have hR : (aliasLp n : ℝ) + 1 ≤ (n : ℝ) := by
        have hnR : (20000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn20k
        linarith
      exact_mod_cast hR
    exact (Nat.sub_le P.1 1).trans (hPb.le.trans (Nat.pow_le_pow_right (by norm_num) hle))
  let dlog : Fin n → ℕ := fun i => bsgsDlog P.1 g (a i : ZMod P.1)
  let rho : ℕ := bsgsDlog P.1 g (t : ZMod P.1)
  have hg_ne : g ≠ 0 := ((isPrimRoot_iff_orderOf (P := P.1) g).mp hpr).1
  have hdlog_spec : ∀ i, g ^ dlog i = (a i : ZMod P.1) := fun i =>
    (bsgsDlog_spec hpr (by
      intro hz; exact hGP.1 i ((ZMod.natCast_eq_zero_iff (a i) P.1).mp hz))).1
  have hGM : ∀ S : Finset (Fin n), S.card = aliasS0 n → ∀ Y₁ ⊆ S, ∀ Y₂ ⊆ S,
      (∑ i ∈ Y₁, (dlog i : ZMod (P.1 - 1)) = ∑ i ∈ Y₂, (dlog i : ZMod (P.1 - 1))) →
      ∏ i ∈ Y₁, a i = ∏ i ∈ Y₂, a i := fun S hSc Y₁ hY₁ Y₂ hY₂ hmod => by
    have hmod_nat : (∑ i ∈ Y₁, dlog i) ≡ (∑ i ∈ Y₂, dlog i) [MOD (P.1 - 1)] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      simpa only [Nat.cast_sum] using hmod
    have hfermat : g ^ (P.1 - 1) = 1 := ZMod.pow_card_sub_one_eq_one hg_ne
    have hpow_mod : ∀ m : ℕ, g ^ m = g ^ (m % (P.1 - 1)) := fun m => by
      conv_lhs => rw [← Nat.div_add_mod m (P.1 - 1)]
      rw [pow_add, pow_mul, hfermat, one_pow, one_mul]
    have hprod_zmod : ((∏ i ∈ Y₁, a i : ℕ) : ZMod P.1) = ((∏ i ∈ Y₂, a i : ℕ) : ZMod P.1) := by
      push_cast
      have h1 : ∏ i ∈ Y₁, (a i : ZMod P.1) = g ^ (∑ i ∈ Y₁, dlog i) := by
        rw [← Finset.prod_pow_eq_pow_sum]
        exact Finset.prod_congr rfl fun i _ => (hdlog_spec i).symm
      have h2 : ∏ i ∈ Y₂, (a i : ZMod P.1) = g ^ (∑ i ∈ Y₂, dlog i) := by
        rw [← Finset.prod_pow_eq_pow_sum]
        exact Finset.prod_congr rfl fun i _ => (hdlog_spec i).symm
      rw [h1, h2, hpow_mod (∑ i ∈ Y₁, dlog i), hpow_mod (∑ i ∈ Y₂, dlog i), hmod_nat]
    have hprod_modEq : (∏ i ∈ Y₁, a i) ≡ (∏ i ∈ Y₂, a i) [MOD P.1] :=
      (ZMod.natCast_eq_natCast_iff _ _ P.1).mp hprod_zmod
    have hdvd := multSparseDisc_dvd_of_prod_modEq a (dyadicPrimePool_prime P.2) hGP.1 hprod_modEq
    have hmem := subset_diff_mem_sparsePairs hSc.le hY₁ hY₂
    have hzero : multSparseDisc a (Y₁ \ Y₂, Y₂ \ Y₁) = 0 := by
      by_contra hne
      exact hGP.2.2 _ hmem hne hdvd
    rw [multSparseDisc_def] at hzero
    dsimp only at hzero
    have hdiff : ∏ i ∈ Y₁ \ Y₂, a i = ∏ i ∈ Y₂ \ Y₁, a i := by omega
    have h1 : ∏ i ∈ Y₁, a i = (∏ i ∈ Y₁ \ Y₂, a i) * ∏ i ∈ Y₁ ∩ Y₂, a i := by
      rw [← Finset.prod_union (Finset.disjoint_sdiff_inter Y₁ Y₂), Finset.sdiff_union_inter]
    have h2 : ∏ i ∈ Y₂, a i = (∏ i ∈ Y₂ \ Y₁, a i) * ∏ i ∈ Y₁ ∩ Y₂, a i := by
      rw [← Finset.prod_union (by rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter Y₂ Y₁),
        Finset.inter_comm, Finset.sdiff_union_inter]
    rw [h1, h2, hdiff]
  have hdrop_s : unifProb (fun ω : AliasCoins n =>
      ∃ s : Fin (12 * n ^ 2 + 1), ∃ I : Finset (Fin n),
        ∑ i ∈ I, (dlog i : ZMod (P.1 - 1)) = (rho : ZMod (P.1 - 1)) ∧
        ∑ i ∈ I, valPos (u i) = s.val ∧
        ∏ i ∈ I, a i ≠ t ∧
        I ∉ spAliasRawOut a t u P g ω s) ≤
      unifProb (fun ω : AliasCoins n =>
        ∃ I : Finset (Fin n),
          ∑ i ∈ I, (dlog i : ZMod (P.1 - 1)) = (rho : ZMod (P.1 - 1)) ∧
          ∏ i ∈ I, a i ≠ t ∧
          ∀ tr : Fin (aliasNumTrials n),
            I ∉ aliasTrialOut (fun i => (dlog i : ZMod (P.1 - 1))) (rho : ZMod (P.1 - 1))
              (spIsNonzeroDisc a t) (ω tr)) := by
    refine unifProb_mono fun ω ⟨s, I, hmod, hsu, hne, hnot⟩ => ⟨I, hmod, hne, fun tr hmem => ?_⟩
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨tr, Finset.mem_univ _, hmem⟩, hsu⟩)
  refine hdrop_s.trans ((unifProb_exists_le _).trans ?_)
  have hI_bd : ∀ I : Finset (Fin n),
      unifProb (fun ω : AliasCoins n =>
        ∑ i ∈ I, (dlog i : ZMod (P.1 - 1)) = (rho : ZMod (P.1 - 1)) ∧
        ∏ i ∈ I, a i ≠ t ∧
        ∀ tr : Fin (aliasNumTrials n),
          I ∉ aliasTrialOut (fun i => (dlog i : ZMod (P.1 - 1))) (rho : ZMod (P.1 - 1))
            (spIsNonzeroDisc a t) (ω tr)) ≤ Real.exp (-(2 * (n : ℝ) + 20)) := fun I => by
    by_cases hcond : ∑ i ∈ I, (dlog i : ZMod (P.1 - 1)) = (rho : ZMod (P.1 - 1)) ∧
        ∏ i ∈ I, a i ≠ t
    · have hmiss := multi_trial_miss_prob_le hn20k hMG hEnt hGap a
        (fun i => (dlog i : ZMod (P.1 - 1))) (rho : ZMod (P.1 - 1)) (spIsNonzeroDisc a t)
        hlow hGM I hcond.1 (fun F X_L X_R hdisj hsymm => by
          unfold spIsNonzeroDisc; rw [decide_eq_true_eq]
          intro heq
          rw [multDiscrepancy_eq_zero_iff_ratProd hapos t F X_L X_R] at heq
          have hμ_eq : (fun i => (if i ∈ X_L then 1 else 0) + (if i ∈ X_R then 1 else 0)) =
              fun i => if i ∈ X_L ∪ X_R then 1 else 0 := funext fun i => by
            by_cases h1 : i ∈ X_L <;> by_cases h2 : i ∈ X_R
            · exact absurd h2 (Finset.disjoint_left.mp hdisj h1)
            · simp [h1, h2]
            · simp [h1, h2]
            · simp [h1, h2]
          rw [hμ_eq, multDiscrepancy_eq_zero_iff_symmDiff hapos t F (X_L ∪ X_R), hsymm] at heq
          exact hcond.2 heq)
      exact (unifProb_mono fun _ h => h.2.2).trans hmiss
    · have hz : unifProb (fun ω : AliasCoins n =>
          ∑ i ∈ I, (dlog i : ZMod (P.1 - 1)) = (rho : ZMod (P.1 - 1)) ∧
          ∏ i ∈ I, a i ≠ t ∧
          ∀ tr : Fin (aliasNumTrials n),
            I ∉ aliasTrialOut (fun i => (dlog i : ZMod (P.1 - 1))) (rho : ZMod (P.1 - 1))
              (spIsNonzeroDisc a t) (ω tr)) = 0 :=
        (unifProb_congr fun _ => ⟨fun h => absurd ⟨h.1, h.2.1⟩ hcond, False.elim⟩).trans
          unifProb_false
      rw [hz]; exact (Real.exp_pos _).le
  refine (Finset.sum_le_sum fun I _ => hI_bd I).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat]
  have h2_le_e : (2 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (2 : ℝ) ^ n ≤ (Real.exp 1) ^ n := pow_le_pow_left₀ (by norm_num) h1 n
      _ = Real.exp (n : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
  have hexp20 : Real.exp (-20 : ℝ) ≤ 1 / 96 := by
    have h1 : (96 : ℝ) ≤ Real.exp 20 := by
      have h10 : (11 : ℝ) ≤ Real.exp 10 := by linarith [Real.add_one_le_exp (10 : ℝ)]
      have hsq : (11 : ℝ) ^ 2 ≤ (Real.exp 10) ^ 2 := by nlinarith [Real.exp_pos (10 : ℝ)]
      have he20 : (Real.exp 10) ^ 2 = Real.exp 20 := by rw [sq, ← Real.exp_add]; norm_num
      linarith
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h1
  calc
    (2 : ℝ) ^ n * Real.exp (-(2 * (n : ℝ) + 20))
        ≤ Real.exp (n : ℝ) * Real.exp (-(2 * (n : ℝ) + 20)) := by gcongr
    _ = Real.exp (-(n : ℝ) - 20) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-20 : ℝ) := Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    _ ≤ 1 / 96 := hexp20

end Papers.subset_sum_product_0488
