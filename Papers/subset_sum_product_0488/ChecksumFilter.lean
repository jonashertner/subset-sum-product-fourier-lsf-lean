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
public import Papers.subset_sum_product_0488.FiniteProbSpace

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Phase 5A: Block-Product Shift Filtering, Coverage & Expected Bucket Sizes

Implements the deterministic Phase 5 parameters, the non-dependent product coin space
`ChkCoins Q n`, block-product filtering (`chkListA`, `chkListB`, `chkMatchSet`, `chkMu`),
single-block Chebyshev + Radon-Nikodym coverage (`block_hit_prob_ge`), union-bounded global
coverage (`checksum_coverage_fail_prob_le`), and exact expected list and match-set size bounds
(`expected_listA_le`, `expected_listB_le`, `expected_matchSet_le`).
-/

public section

namespace Papers.subset_sum_product_0488

open scoped BigOperators

/-! ### Part 1: Finite Probability Space Helpers (`unifAvg_selectRow`, `unifProb_restrict_rows`) -/

lemma unifAvg_eq_unifExp {Q n : ℕ} [NeZero Q] (f : (Fin n → ZMod Q) → ℝ) :
    unifAvg f = unifExp f := by
  rw [unifAvg_def, unifExp_def, card_pi_zmod]

/-- Selecting one row `row i : Fin M` per coordinate `i : Fin n` from an `M × n` uniform array
pushes the uniform distribution identically to uniform on `Fin n → ZMod Q`. -/
theorem unifAvg_selectRow {M n Q : ℕ} (hM : 0 < M) [NeZero Q]
    (row : Fin n → Fin M) (f : (Fin n → ZMod Q) → ℝ) :
    unifAvg (fun θ : Fin M → Fin n → ZMod Q => f (fun i => θ (row i) i)) = unifAvg f := by
  let z0 : Fin M := ⟨0, hM⟩
  let eSwap : (Fin M → Fin n → ZMod Q) ≃ (Fin M → Fin n → ZMod Q) :=
    { toFun := fun θ j i => θ (Equiv.swap z0 (row i) j) i
      invFun := fun θ j i => θ (Equiv.swap z0 (row i) j) i
      left_inv := fun θ => funext fun j => funext fun i => by simp
      right_inv := fun θ => funext fun j => funext fun i => by simp }
  have h1 : unifAvg (fun θ : Fin M → Fin n → ZMod Q => f (fun i => θ (row i) i)) =
      unifAvg (fun θ : Fin M → Fin n → ZMod Q => f (fun i => θ z0 i)) := by
    rw [← unifAvg_equiv eSwap (fun θ : Fin M → Fin n → ZMod Q => f (fun i => θ (row i) i))]
    refine congrArg unifAvg (funext fun θ => congrArg f (funext fun i => ?_))
    change θ (Equiv.swap z0 (row i) (row i)) i = θ z0 i
    rw [Equiv.swap_apply_right]
  rw [h1]
  let eSplit : (Fin M → Fin n → ZMod Q) ≃
      ({j : Fin M // j = z0} → Fin n → ZMod Q) × ({j : Fin M // j ≠ z0} → Fin n → ZMod Q) :=
    Equiv.piEquivPiSubtypeProd (fun j : Fin M => j = z0) (fun _ => Fin n → ZMod Q)
  let eHead : ({j : Fin M // j = z0} → Fin n → ZMod Q) ≃ (Fin n → ZMod Q) :=
    { toFun := fun g => g ⟨z0, rfl⟩
      invFun := fun v _ => v
      left_inv := fun g => funext fun ⟨j, hj⟩ => by subst hj; rfl
      right_inv := fun _ => rfl }
  let eAll : (Fin M → Fin n → ZMod Q) ≃
      (Fin n → ZMod Q) × ({j : Fin M // j ≠ z0} → Fin n → ZMod Q) :=
    eSplit.trans (Equiv.prodCongr eHead (Equiv.refl _))
  have h2 : (fun θ : Fin M → Fin n → ZMod Q => f (fun i => θ z0 i)) =
      fun θ => (fun p : (Fin n → ZMod Q) × ({j : Fin M // j ≠ z0} → Fin n → ZMod Q) =>
        f p.1) (eAll θ) := funext fun _ => rfl
  rw [h2, unifAvg_equiv eAll
    (fun p : (Fin n → ZMod Q) × ({j : Fin M // j ≠ z0} → Fin n → ZMod Q) => f p.1),
    unifAvg_prod (fun (v : Fin n → ZMod Q)
      (_ : {j : Fin M // j ≠ z0} → Fin n → ZMod Q) => f v)]
  have : Nonempty ({j : Fin M // j ≠ z0} → Fin n → ZMod Q) := ⟨fun _ _ => 0⟩
  simp_rw [unifAvg_const]

/-- Restricting an array `Fin M → α` to its first `m ≤ M` rows preserves uniform probability. -/
theorem unifProb_restrict_rows {α : Type*} [Fintype α] [Nonempty α] {M m : ℕ} (hm : m ≤ M)
    (E : (Fin m → α) → Prop) :
    unifProb (fun θ : Fin M → α => E (fun j : Fin m => θ ⟨j.val, lt_of_lt_of_le j.isLt hm⟩)) =
      unifProb E := by
  let eSplit : (Fin M → α) ≃ ({j : Fin M // j.val < m} → α) × ({j : Fin M // ¬ j.val < m} → α) :=
    Equiv.piEquivPiSubtypeProd (fun j : Fin M => j.val < m) (fun _ => α)
  let eFin : Fin m ≃ {j : Fin M // j.val < m} :=
    { toFun := fun j => ⟨⟨j.val, lt_of_lt_of_le j.isLt hm⟩, j.isLt⟩
      invFun := fun j => ⟨j.1.val, j.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eHead : ({j : Fin M // j.val < m} → α) ≃ (Fin m → α) :=
    Equiv.arrowCongr eFin.symm (Equiv.refl α)
  let eAll : (Fin M → α) ≃ (Fin m → α) × ({j : Fin M // ¬ j.val < m} → α) :=
    eSplit.trans (Equiv.prodCongr eHead (Equiv.refl _))
  have hcomp : (fun θ : Fin M → α => E (fun j : Fin m => θ ⟨j.val, lt_of_lt_of_le j.isLt hm⟩)) =
      fun θ => (fun p : (Fin m → α) × ({j : Fin M // ¬ j.val < m} → α) => E p.1) (eAll θ) := rfl
  rw [hcomp, unifProb_equiv eAll
    (fun p : (Fin m → α) × ({j : Fin M // ¬ j.val < m} → α) => E p.1)]
  exact unifProb_prod_fst E

/-- Projecting `Fin n → ZMod Q` onto a subset `S : Finset (Fin n)` preserves uniform probability. -/
theorem unifProb_restrict_finset {n Q : ℕ} [NeZero Q] (S : Finset (Fin n))
    (E : (Fin S.card → ZMod Q) → Prop) (eS : Fin S.card ≃ {i : Fin n // i ∈ S}) :
    unifProb (fun v : Fin n → ZMod Q => E (fun j => v (eS j).1)) = unifProb E := by
  let eSplit : (Fin n → ZMod Q) ≃ ({i : Fin n // i ∈ S} → ZMod Q) ×
      ({i : Fin n // i ∉ S} → ZMod Q) :=
    Equiv.piEquivPiSubtypeProd (fun i : Fin n => i ∈ S) (fun _ => ZMod Q)
  let eHead : ({i : Fin n // i ∈ S} → ZMod Q) ≃ (Fin S.card → ZMod Q) :=
    Equiv.arrowCongr eS.symm (Equiv.refl (ZMod Q))
  let eAll : (Fin n → ZMod Q) ≃ (Fin S.card → ZMod Q) × ({i : Fin n // i ∉ S} → ZMod Q) :=
    eSplit.trans (Equiv.prodCongr eHead (Equiv.refl _))
  have hcomp : (fun v : Fin n → ZMod Q => E (fun j => v (eS j).1)) =
      fun v => (fun p : (Fin S.card → ZMod Q) × ({i : Fin n // i ∉ S} → ZMod Q) =>
        E p.1) (eAll v) := rfl
  rw [hcomp, unifProb_equiv eAll
    (fun p : (Fin S.card → ZMod Q) × ({i : Fin n // i ∉ S} → ZMod Q) => E p.1)]
  have : Nonempty ({i : Fin n // i ∉ S} → ZMod Q) := ⟨fun _ => 0⟩
  exact unifProb_prod_fst E

/-! ### Part 2: Phase 5 Deterministic Parameters & Concrete Coin Space -/

/-- Number of shifts `M_r(π)` for block `r` in pattern `π`. -/
noncomputable def chkBlockShifts (n : ℕ) (π : ChkPat) (r : Fin chkBBlk) : ℕ :=
  max 1 (Nat.ceil (4 * (n : ℝ) * (2 : ℝ) ^ (patD n π r + 2 * chkEps * ((chkBlk n r).card : ℝ))))

/-- Uniform upper bound `chkMaxBlockShifts n ≥ chkBlockShifts n π r` independent of `π, r`. -/
noncomputable def chkMaxBlockShifts (n : ℕ) : ℕ :=
  max 1 (Nat.ceil (4 * (n : ℝ) * (2 : ℝ) ^ (34 * ((n / chkBBlk + 1 : ℕ) : ℝ))))

lemma chkBlockShifts_pos (n : ℕ) (π : ChkPat) (r : Fin chkBBlk) :
    0 < chkBlockShifts n π r :=
  lt_of_lt_of_le one_pos (le_max_left _ _)

lemma chkMaxBlockShifts_pos (n : ℕ) : 0 < chkMaxBlockShifts n :=
  lt_of_lt_of_le one_pos (le_max_left _ _)

lemma chkBlockShifts_ge_real (n : ℕ) (π : ChkPat) (r : Fin chkBBlk) :
    4 * (n : ℝ) * (2 : ℝ) ^ (patD n π r + 2 * chkEps * ((chkBlk n r).card : ℝ)) ≤
      (chkBlockShifts n π r : ℝ) := by
  unfold chkBlockShifts
  rw [Nat.cast_max, Nat.cast_one]
  exact le_trans (Nat.le_ceil _) (le_max_right _ _)

lemma chkBlockShifts_le_max (n : ℕ) (π : ChkPat) (r : Fin chkBBlk) :
    chkBlockShifts n π r ≤ chkMaxBlockShifts n := by
  unfold chkBlockShifts chkMaxBlockShifts
  refine max_le_max_left 1 (Nat.ceil_mono ?_)
  refine mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) (by positivity)
  have hD := (patD_bounds n π r).2
  have hcard : ((chkBlk n r).card : ℝ) ≤ ((n / chkBBlk + 1 : ℕ) : ℝ) := by
    exact_mod_cast chkBlk_card_le n r
  have heps : 2 * chkEps ≤ 1 := by rw [chkEps_eq]; norm_num
  have hnn : (0 : ℝ) ≤ ((chkBlk n r).card : ℝ) := Nat.cast_nonneg _
  nlinarith

lemma chkBlockShifts_le_real {n : ℕ} (hn : 1 ≤ n) (π : ChkPat) (r : Fin chkBBlk) :
    (chkBlockShifts n π r : ℝ) ≤
      8 * (n : ℝ) * (2 : ℝ) ^ (patD n π r + 2 * chkEps * ((chkBlk n r).card : ℝ)) := by
  unfold chkBlockShifts
  have hD0 : 0 ≤ patD n π r + 2 * chkEps * ((chkBlk n r).card : ℝ) := by
    have := (patD_bounds n π r).1
    have := chkEps_pos
    positivity
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (patD n π r + 2 * chkEps * ((chkBlk n r).card : ℝ)) :=
    Real.one_le_rpow (by norm_num) hD0
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hval_ge : (1 : ℝ) ≤ 4 * (n : ℝ) * (2 : ℝ) ^ (patD n π r + 2 * chkEps *
      ((chkBlk n r).card : ℝ)) := by nlinarith
  have hceil_lt := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ 4 * (n : ℝ) *
    (2 : ℝ) ^ (patD n π r + 2 * chkEps * ((chkBlk n r).card : ℝ)))
  rw [Nat.cast_max, Nat.cast_one]
  exact max_le (by linarith) (by linarith)

/-- Greedy active block set `R_π` for pattern `π`. -/
noncomputable def chkActiveBlocks (n : ℕ) (π : ChkPat) : Finset (Fin chkBBlk) :=
  selectBlocks (patU n π) (patV n π) (certBVcap * (n : ℝ))

lemma chkActiveBlocks_def (n : ℕ) (π : ChkPat) :
    chkActiveBlocks n π = selectBlocks (patU n π) (patV n π) (certBVcap * (n : ℝ)) := by rfl

/-- Pattern-dependent MitM split parameter `S_H(π) = max 1 ⌊2^{τ_B n - ∑_{R_π} α_π}⌋`. -/
noncomputable def chkSplitS (n : ℕ) (π : ChkPat) : ℕ :=
  max 1 (Nat.floor ((2 : ℝ) ^ (certBTau * (n : ℝ) - ∑ r ∈ chkActiveBlocks n π, patAlpha n π r)))

lemma chkSplitS_pos (n : ℕ) (π : ChkPat) : 0 < chkSplitS n π :=
  lt_of_lt_of_le one_pos (le_max_left _ _)

lemma chkSplitS_bounds {n : ℕ} (hn : 40 ≤ n) (π : ChkPat) :
    let alphaSum := ∑ r ∈ chkActiveBlocks n π, patAlpha n π r
    (1 / 2 : ℝ) * (2 : ℝ) ^ (certBTau * (n : ℝ) - alphaSum) ≤ (chkSplitS n π : ℝ) ∧
    (chkSplitS n π : ℝ) ≤ (2 : ℝ) ^ (certBTau * (n : ℝ) - alphaSum) ∧
    (chkSplitS n π : ℝ) ≤ (2 : ℝ) ^ (certBTau * (n : ℝ)) := by
  intro alphaSum
  have hnR : (40 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hBv : 0 < certBVcap * (n : ℝ) := by rw [certBVcap_eq]; positivity
  have hdic := selectBlocks_dichotomy (patU n π) (patV n π) (patV_nonneg n π) hBv
  have halpha_le_v : alphaSum ≤ ∑ r ∈ chkActiveBlocks n π, patV n π r := by
    refine Finset.sum_le_sum fun r _ => ?_
    rw [patV_eq]; linarith [patGamma_nonneg n π r]
  have halpha_le : alphaSum ≤ certBVcap * (n : ℝ) := halpha_le_v.trans hdic.1
  have halpha_nn : 0 ≤ alphaSum := Finset.sum_nonneg fun r _ => patAlpha_nonneg n π r
  have hexp_ge : 1 ≤ certBTau * (n : ℝ) - alphaSum := by
    rw [certBVcap_eq] at halpha_le
    rw [certBTau_eq]
    linarith
  have hpow_ge : (2 : ℝ) ≤ (2 : ℝ) ^ (certBTau * (n : ℝ) - alphaSum) := by
    calc
      (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ (2 : ℝ) ^ (certBTau * (n : ℝ) - alphaSum) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_ge
  have hfl_le : (Nat.floor ((2 : ℝ) ^ (certBTau * (n : ℝ) - alphaSum)) : ℝ) ≤
      (2 : ℝ) ^ (certBTau * (n : ℝ) - alphaSum) :=
    Nat.floor_le (by linarith)
  have hfl_gt : (2 : ℝ) ^ (certBTau * (n : ℝ) - alphaSum) - 1 <
      (Nat.floor ((2 : ℝ) ^ (certBTau * (n : ℝ) - alphaSum)) : ℝ) := by
    linarith [Nat.lt_floor_add_one ((2 : ℝ) ^ (certBTau * (n : ℝ) - alphaSum))]
  unfold chkSplitS
  rw [Nat.cast_max, Nat.cast_one]
  refine ⟨?_, ?_, ?_⟩
  · exact le_trans (by linarith) (le_max_right _ _)
  · exact max_le (by linarith) hfl_le
  · refine (max_le (by linarith) hfl_le).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- Exact-enumeration vs sampling regime split for pattern `π`. -/
def chkIsExact (n : ℕ) (π : ChkPat) : Prop :=
  certBDelta * (n : ℝ) - 100 * ((n / chkBBlk + 1 : ℕ) : ℝ) ≤
    ∑ r ∈ chkActiveBlocks n π, patU n π r

lemma chkIsExact_iff (n : ℕ) (π : ChkPat) :
    chkIsExact n π ↔
      certBDelta * (n : ℝ) - 100 * ((n / chkBBlk + 1 : ℕ) : ℝ) ≤
        ∑ r ∈ chkActiveBlocks n π, patU n π r := by rfl

/-- Number of i.i.d. importance samples `N_s = max 1 ⌈2^{τ_B * n}⌉`. -/
noncomputable def chkNumSamples (n : ℕ) : ℕ :=
  max 1 (Nat.ceil ((2 : ℝ) ^ (certBTau * (n : ℝ))))

lemma chkNumSamples_pos (n : ℕ) : 0 < chkNumSamples n :=
  lt_of_lt_of_le one_pos (le_max_left _ _)

lemma chkNumSamples_ge (n : ℕ) : (2 : ℝ) ^ (certBTau * (n : ℝ)) ≤ (chkNumSamples n : ℝ) := by
  unfold chkNumSamples
  rw [Nat.cast_max, Nat.cast_one]
  exact le_trans (Nat.le_ceil _) (le_max_right _ _)

lemma chkNumSamples_le (n : ℕ) : (chkNumSamples n : ℝ) ≤ 2 * (2 : ℝ) ^ (certBTau * (n : ℝ)) := by
  unfold chkNumSamples
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (certBTau * (n : ℝ)) :=
    Real.one_le_rpow (by norm_num) (by rw [certBTau_eq]; positivity)
  have hlt := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ (2 : ℝ) ^ (certBTau * (n : ℝ)))
  rw [Nat.cast_max, Nat.cast_one]
  exact max_le (by linarith) (by linarith)

/-- Universal deterministic upper bound on `matchSet.card` for any group with
`|G| ≤ 2^{n + 8} * (12 * n^2 + 1)`. -/
noncomputable def chkMaxMatchBound (n : ℕ) : ℕ :=
  (chkMaxBlockShifts n) ^ chkBBlk * (2 ^ (n + 10) * (12 * n ^ 2 + 1) + 1)

/-- Single non-dependent Phase 5 coin space for modulus `Q` and input size `n`. -/
abbrev ChkCoins (Q n : ℕ) :=
  (Fin n → ZMod Q) ×
  (Fin (chkMaxBlockShifts n) → Fin n → ZMod Q) ×
  (Fin (chkNumSamples n) → Fin (Nat.factorial (chkMaxMatchBound n)))

instance instNonemptyChkCoins (Q n : ℕ) : Nonempty (ChkCoins Q n) :=
  ⟨(fun _ => 0, fun _ _ => 0, fun _ => ⟨0, Nat.factorial_pos _⟩)⟩

/-! ### Part 3: Concrete Block-Product Filtering, Match Set, Multiplicity & Coverage -/

section Filtering

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
variable {Q n : ℕ} [NeZero Q]

/-- Block-product bucket index type for pattern `π`. -/
abbrev ChkBkt (n : ℕ) (π : ChkPat) :=
  ∀ r : {r : Fin chkBBlk // r ∈ chkActiveBlocks n π}, Fin (chkBlockShifts n π r.1)

/-- Single-block left filter condition on `h : GS.splitH (chkSplitS n π)`. -/
def passBlockA (GS : GroupSplit G Q) (b : Fin n → G) (φ : Fin n → ZMod Q)
    (π : ChkPat) (r : Fin chkBBlk) (θrow : Fin n → ZMod Q)
    (h : GS.splitH (chkSplitS n π)) : Prop :=
  patA n π r - chkEps * ((chkBlk n r).card : ℝ) ≤
    ∑ i ∈ chkBlk n r,
      Real.logb 2 (finfStar Q (φ i + GS.FG.angle (GS.hMap (chkSplitS n π) h) (b i) + θrow i))

/-- Single-block right filter condition on `l : GS.splitL (chkSplitS n π)`. -/
def passBlockB (GS : GroupSplit G Q) (b : Fin n → G)
    (π : ChkPat) (r : Fin chkBBlk) (θrow : Fin n → ZMod Q)
    (l : GS.splitL (chkSplitS n π)) : Prop :=
  patE n π r - chkEps * ((chkBlk n r).card : ℝ) ≤
    ∑ i ∈ chkBlk n r,
      Real.logb 2 (fingStar Q (θrow i - GS.FG.angle (GS.lMap (chkSplitS n π) l) (b i)))

/-- Left filtered bucket `A_ν` for shift tuple `ν : ChkBkt n π`. -/
noncomputable def chkListA (GS : GroupSplit G Q) (b : Fin n → G) (φ : Fin n → ZMod Q)
    (θ : Fin (chkMaxBlockShifts n) → Fin n → ZMod Q) (π : ChkPat) (ν : ChkBkt n π) :
    Finset (GS.splitH (chkSplitS n π)) :=
  letI := GS.instFintypeH (chkSplitS n π)
  letI := Classical.decPred (fun h : GS.splitH (chkSplitS n π) =>
    ∀ r : {r // r ∈ chkActiveBlocks n π},
      passBlockA GS b φ π r.1
        (θ ⟨(ν r).val, lt_of_lt_of_le (ν r).isLt (chkBlockShifts_le_max n π r.1)⟩) h)
  Finset.univ.filter (fun h =>
    ∀ r : {r // r ∈ chkActiveBlocks n π},
      passBlockA GS b φ π r.1
        (θ ⟨(ν r).val, lt_of_lt_of_le (ν r).isLt (chkBlockShifts_le_max n π r.1)⟩) h)

/-- Right filtered bucket `B_ν` for shift tuple `ν : ChkBkt n π`. -/
noncomputable def chkListB (GS : GroupSplit G Q) (b : Fin n → G)
    (θ : Fin (chkMaxBlockShifts n) → Fin n → ZMod Q) (π : ChkPat) (ν : ChkBkt n π) :
    Finset (GS.splitL (chkSplitS n π)) :=
  letI := GS.instFintypeL (chkSplitS n π)
  letI := Classical.decPred (fun l : GS.splitL (chkSplitS n π) =>
    ∀ r : {r // r ∈ chkActiveBlocks n π},
      passBlockB GS b π r.1
        (θ ⟨(ν r).val, lt_of_lt_of_le (ν r).isLt (chkBlockShifts_le_max n π r.1)⟩) l)
  Finset.univ.filter (fun l =>
    ∀ r : {r // r ∈ chkActiveBlocks n π},
      passBlockB GS b π r.1
        (θ ⟨(ν r).val, lt_of_lt_of_le (ν r).isLt (chkBlockShifts_le_max n π r.1)⟩) l)

/-- Tagged matching-pair `Finset` across all shift tuples `ν : ChkBkt n π`. -/
noncomputable def chkMatchSet (GS : GroupSplit G Q) (b : Fin n → G) (φ : Fin n → ZMod Q)
    (θ : Fin (chkMaxBlockShifts n) → Fin n → ZMod Q) (π : ChkPat) :
    Finset (Σ _ν : ChkBkt n π, GS.splitH (chkSplitS n π) × GS.splitL (chkSplitS n π)) :=
  (Finset.univ : Finset (ChkBkt n π)).sigma (fun ν => chkListA GS b φ θ π ν ×ˢ chkListB GS b θ π ν)

/-- Frequency projection `comb ⟨ν, (h, l)⟩ = hMap h + lMap l`. -/
noncomputable def chkComb (GS : GroupSplit G Q) (π : ChkPat)
    (m : Σ _ν : ChkBkt n π, GS.splitH (chkSplitS n π) × GS.splitL (chkSplitS n π)) : G :=
  GS.hMap (chkSplitS n π) m.2.1 + GS.lMap (chkSplitS n π) m.2.2

/-- Match multiplicity `mu_π(k)` counting tagged pairs mapping to frequency `k`. -/
noncomputable def chkMu (GS : GroupSplit G Q) (b : Fin n → G) (φ : Fin n → ZMod Q)
    (θ : Fin (chkMaxBlockShifts n) → Fin n → ZMod Q) (π : ChkPat) (k : G) : ℕ :=
  ((chkMatchSet GS b φ θ π).filter (fun m => chkComb GS π m = k)).card

lemma mem_chkListA_iff (GS : GroupSplit G Q) (b : Fin n → G) (φ : Fin n → ZMod Q)
    (θ : Fin (chkMaxBlockShifts n) → Fin n → ZMod Q) (π : ChkPat) (ν : ChkBkt n π)
    (h : GS.splitH (chkSplitS n π)) :
    h ∈ chkListA GS b φ θ π ν ↔
      ∀ r : {r // r ∈ chkActiveBlocks n π},
        passBlockA GS b φ π r.1
          (θ ⟨(ν r).val, lt_of_lt_of_le (ν r).isLt (chkBlockShifts_le_max n π r.1)⟩) h := by
  unfold chkListA
  simp

lemma mem_chkListB_iff (GS : GroupSplit G Q) (b : Fin n → G)
    (θ : Fin (chkMaxBlockShifts n) → Fin n → ZMod Q) (π : ChkPat) (ν : ChkBkt n π)
    (l : GS.splitL (chkSplitS n π)) :
    l ∈ chkListB GS b θ π ν ↔
      ∀ r : {r // r ∈ chkActiveBlocks n π},
        passBlockB GS b π r.1
          (θ ⟨(ν r).val, lt_of_lt_of_le (ν r).isLt (chkBlockShifts_le_max n π r.1)⟩) l := by
  unfold chkListB
  simp

lemma chkMu_def (GS : GroupSplit G Q) (b : Fin n → G) (φ : Fin n → ZMod Q)
    (θ : Fin (chkMaxBlockShifts n) → Fin n → ZMod Q) (π : ChkPat) (k : G) :
    chkMu GS b φ θ π k =
      ((chkMatchSet GS b φ θ π).filter (fun m => chkComb GS π m = k)).card := by rfl

lemma chkMatchSet_card (GS : GroupSplit G Q) (b : Fin n → G) (φ : Fin n → ZMod Q)
    (θ : Fin (chkMaxBlockShifts n) → Fin n → ZMod Q) (π : ChkPat) :
    (chkMatchSet GS b φ θ π).card =
      ∑ ν : ChkBkt n π, (chkListA GS b φ θ π ν).card * (chkListB GS b θ π ν).card := by
  unfold chkMatchSet
  rw [Finset.card_sigma]
  refine Finset.sum_congr rfl fun ν _ => Finset.card_product _ _

private lemma finset_prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have hfga : f a ≤ g a := hfg a (Finset.mem_insert_self a t)
    have hft : 0 ≤ ∏ i ∈ t, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have iht := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hfga iht hft (hfa.trans hfga)

lemma card_chkBkt_le {n : ℕ} (hn : 1 ≤ n) (π : ChkPat) :
    (Fintype.card (ChkBkt n π) : ℝ) ≤
      (8 * (n : ℝ)) ^ chkBBlk *
        (2 : ℝ) ^ ((∑ r ∈ chkActiveBlocks n π, patD n π r) + 2 * chkEps * (n : ℝ)) := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin, Nat.cast_prod]
  have h1 : ∏ r : {r : Fin chkBBlk // r ∈ chkActiveBlocks n π}, (chkBlockShifts n π r.1 : ℝ) ≤
      ∏ r : {r : Fin chkBBlk // r ∈ chkActiveBlocks n π},
        (8 * (n : ℝ) * (2 : ℝ) ^ (patD n π r.1 + 2 * chkEps * ((chkBlk n r.1).card : ℝ))) :=
    finset_prod_le_prod_of_nonneg Finset.univ _ _ (fun _ _ => Nat.cast_nonneg _)
      (fun r _ => chkBlockShifts_le_real hn π r.1)
  refine h1.trans ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
    ← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hpow1 : (8 * (n : ℝ)) ^ (chkActiveBlocks n π).card ≤ (8 * (n : ℝ)) ^ chkBBlk := by
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact pow_le_pow_right₀ (by linarith)
      ((Finset.card_le_univ _).trans_eq (Fintype.card_fin chkBBlk))
  have hsum_eq : ∑ r : {r : Fin chkBBlk // r ∈ chkActiveBlocks n π},
      (patD n π r.1 + 2 * chkEps * ((chkBlk n r.1).card : ℝ)) =
      (∑ r ∈ chkActiveBlocks n π, patD n π r) +
        2 * chkEps * (∑ r ∈ chkActiveBlocks n π, ((chkBlk n r).card : ℝ)) := by
    rw [Finset.sum_coe_sort (chkActiveBlocks n π)
      (fun r => patD n π r + 2 * chkEps * ((chkBlk n r).card : ℝ)),
      Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcard_sum : ∑ r ∈ chkActiveBlocks n π, ((chkBlk n r).card : ℝ) ≤ (n : ℝ) := by
    calc
      ∑ r ∈ chkActiveBlocks n π, ((chkBlk n r).card : ℝ)
          ≤ ∑ r : Fin chkBBlk, ((chkBlk n r).card : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
      _ = (n : ℝ) := by exact_mod_cast chkBlk_sum_card n
  rw [hsum_eq]
  refine mul_le_mul hpow1
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by have := chkEps_pos; nlinarith))
    (Real.rpow_pos_of_pos (by norm_num) _).le (by positivity)

lemma chkMatchSet_card_le_bound (GS : GroupSplit G Q) (b : Fin n → G) (φ : Fin n → ZMod Q)
    (θ : Fin (chkMaxBlockShifts n) → Fin n → ZMod Q) (π : ChkPat)
    (hS : chkSplitS n π ≤ GS.maxS)
    (hG : (Fintype.card G : ℝ) ≤ (2 : ℝ) ^ (n + 8) * (12 * (n : ℝ) ^ 2 + 1)) :
    (chkMatchSet GS b φ θ π).card ≤ chkMaxMatchBound n := by
  let _ := GS.instFintypeH (chkSplitS n π)
  let _ := GS.instFintypeL (chkSplitS n π)
  have hcard : (chkMatchSet GS b φ θ π).card ≤
      Fintype.card (ChkBkt n π) * (Fintype.card (GS.splitH (chkSplitS n π)) *
        Fintype.card (GS.splitL (chkSplitS n π))) := by
    rw [chkMatchSet_card]
    calc
      ∑ ν : ChkBkt n π, (chkListA GS b φ θ π ν).card * (chkListB GS b θ π ν).card
          ≤ ∑ _ν : ChkBkt n π, Fintype.card (GS.splitH (chkSplitS n π)) *
              Fintype.card (GS.splitL (chkSplitS n π)) :=
            Finset.sum_le_sum fun ν _ =>
              Nat.mul_le_mul (Finset.card_le_univ _) (Finset.card_le_univ _)
      _ = Fintype.card (ChkBkt n π) * (Fintype.card (GS.splitH (chkSplitS n π)) *
              Fintype.card (GS.splitL (chkSplitS n π))) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hbkt : Fintype.card (ChkBkt n π) ≤ (chkMaxBlockShifts n) ^ chkBBlk := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin]
    have hprod_le : ∏ r : {r : Fin chkBBlk // r ∈ chkActiveBlocks n π}, chkBlockShifts n π r.1 ≤
        ∏ _r : {r : Fin chkBBlk // r ∈ chkActiveBlocks n π}, chkMaxBlockShifts n :=
      Finset.prod_le_prod (fun r _ => chkBlockShifts_le_max n π r.1)
    refine hprod_le.trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    exact Nat.pow_le_pow_right (chkMaxBlockShifts_pos n)
      ((Finset.card_le_univ _).trans_eq (Fintype.card_fin chkBBlk))
  have hprod : Fintype.card (GS.splitH (chkSplitS n π)) *
      Fintype.card (GS.splitL (chkSplitS n π)) ≤ 2 ^ (n + 10) * (12 * n ^ 2 + 1) + 1 := by
    have hR := GS.cardProd_le (chkSplitS n π) (chkSplitS_pos n π) hS
    have hR2 : ((Fintype.card (GS.splitH (chkSplitS n π)) *
        Fintype.card (GS.splitL (chkSplitS n π)) : ℕ) : ℝ) ≤
        ((2 ^ (n + 10) * (12 * n ^ 2 + 1) + 1 : ℕ) : ℝ) := by
      push_cast
      have hpow : (2 : ℝ) * (2 : ℝ) ^ (n + 8) ≤ (2 : ℝ) ^ (n + 10) := by
        conv_rhs => rw [show n + 10 = (n + 8) + 2 by omega, pow_add]
        have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ (n + 8) := by positivity
        nlinarith
      have hpoly : (0 : ℝ) ≤ 12 * (n : ℝ) ^ 2 + 1 := by positivity
      nlinarith
    exact_mod_cast hR2
  exact hcard.trans (Nat.mul_le_mul hbkt hprod)

/-- Single-block Chebyshev + Radon-Nikodym hit probability lower bound (`block_hit_prob_ge`). -/
theorem block_hit_prob_ge (GS : GroupSplit G Q) (b : Fin n → G) (φ : Fin n → ZMod Q)
    (hn : chkBBlk * (24576 * 100000000000000 + 1) ≤ n)
    {π : ChkPat} {k : G} (hk : patternOf (shiftedAngle GS.FG b φ k) = π)
    {h : GS.splitH (chkSplitS n π)} {l : GS.splitL (chkSplitS n π)}
    (hhl : GS.hMap (chkSplitS n π) h + GS.lMap (chkSplitS n π) l = k)
    (r : Fin chkBBlk) :
    (1 / 2 : ℝ) * (2 : ℝ) ^ (-(patD n π r + 2 * chkEps * ((chkBlk n r).card : ℝ))) ≤
      unifProb (fun θrow : Fin n → ZMod Q =>
        passBlockA GS b φ π r θrow h ∧ passBlockB GS b π r θrow l) := by
  classical
  have hn_blk : chkBBlk ≤ n :=
    le_trans (Nat.le_mul_of_pos_right chkBBlk (by norm_num)) hn
  set m : ℕ := (chkBlk n r).card
  have hm_ge : 24576 * 100000000000000 + 1 ≤ m := by
    have hdiv : 24576 * 100000000000000 + 1 ≤ n / chkBBlk :=
      (Nat.le_div_iff_mul_le chkBBlk_pos).mpr (by rw [mul_comm]; exact hn)
    exact hdiv.trans (chkBlk_card_ge n r)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  let eBlk : Fin m ≃ {i : Fin n // i ∈ chkBlk n r} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe (chkBlk n r))).symm
  let x : Fin n → ZMod Q := shiftedAngle GS.FG b φ k
  let sL : Fin m → ZMod Q := fun j => GS.FG.angle (GS.lMap (chkSplitS n π) l) (b (eBlk j).1)
  have hshift_eq : ∀ (θrow : Fin n → ZMod Q) (j : Fin m),
      φ (eBlk j).1 + GS.FG.angle (GS.hMap (chkSplitS n π) h) (b (eBlk j).1) + θrow (eBlk j).1 =
        x (eBlk j).1 + (θrow (eBlk j).1 - sL j) := fun θrow j => by
    dsimp only [x, sL]
    rw [shiftedAngle_def, ← hhl, GS.angle_add_left]
    abel
  let p : Fin m → ZMod Q → ℝ := fun j w => finK Q (x (eBlk j).1) w
  have hp_pos : ∀ j w, 0 < p j w := fun j w => finK_pos Q _ w
  have hp_avg : ∀ j, (∑ w : ZMod Q, p j w) / (Q : ℝ) = 1 := fun j => finK_avg Q _
  let D_r : ℝ := ∑ j : Fin m, finD Q (x (eBlk j).1)
  let A_r : ℝ := ∑ j : Fin m, finA Q (x (eBlk j).1)
  let E_r : ℝ := ∑ j : Fin m, finE Q (x (eBlk j).1)
  let Egood : Finset (Fin m → ZMod Q) := Finset.univ.filter (fun w : Fin m → ZMod Q =>
    (∑ j : Fin m, Real.logb 2 (p j (w j))) ≤ D_r + chkEps * (m : ℝ) ∧
    A_r - chkEps * (m : ℝ) ≤ ∑ j : Fin m, Real.logb 2 (finfStar Q (x (eBlk j).1 + w j)) ∧
    E_r - chkEps * (m : ℝ) ≤ ∑ j : Fin m, Real.logb 2 (fingStar Q (w j)))
  have hsum_blk : ∀ (f : Fin n → ℝ), ∑ i ∈ chkBlk n r, f i = ∑ j : Fin m, f (eBlk j).1 := by
    intro f
    rw [← Finset.sum_coe_sort (chkBlk n r) f]
    exact (Fintype.sum_equiv eBlk _ _ (fun _ => rfl)).symm
  have happrox := patternOf_approx hn_blk x hk r
  have hDr_eq : D_r = ∑ i ∈ chkBlk n r, finD Q (x i) := (hsum_blk (fun i => finD Q (x i))).symm
  have hAr_eq : A_r = ∑ i ∈ chkBlk n r, finA Q (x i) := (hsum_blk (fun i => finA Q (x i))).symm
  have hEr_eq : E_r = ∑ i ∈ chkBlk n r, finE Q (x i) := (hsum_blk (fun i => finE Q (x i))).symm
  have hcheb : ∀ (f : Fin m → ZMod Q → ℝ) (μ : Fin m → ℝ),
      (∀ j, (∑ w : ZMod Q, p j w * f j w) / (Q : ℝ) = μ j) →
      (∀ j w, |f j w - μ j| ≤ 64) →
      prodExp p (fun w => if chkEps * (m : ℝ) < |∑ j : Fin m, (f j (w j) - μ j)| then 1 else 0) ≤
        1 / 6 := by
    intro f μ hmean hbd
    let g : Fin m → ZMod Q → ℝ := fun j w => f j w - μ j
    have hg_mean : ∀ j, (∑ w : ZMod Q, p j w * g j w) / (Q : ℝ) = 0 := fun j => by
      dsimp only [g]
      have h1 : ∀ w, p j w * (f j w - μ j) = p j w * f j w - μ j * p j w := fun w => by ring
      simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, sub_div, mul_div_assoc,
        hmean j, hp_avg j, mul_one, sub_self]
    have hvar := prodExp_sum_sq_le (fun j w => (hp_pos j w).le) hp_avg g hg_mean hbd
    let Bad := Finset.univ.filter (fun w : Fin m → ZMod Q =>
      chkEps * (m : ℝ) < |∑ j : Fin m, g j (w j)|)
    have hmark := prodExp_markov (fun j w => (hp_pos j w).le) Bad
      (fun w => (∑ j : Fin m, g j (w j)) ^ 2) (fun _ => sq_nonneg _)
      (sq_pos_of_pos (mul_pos chkEps_pos hm_pos)) (fun w hw => by
        have hlt := (Finset.mem_filter.mp hw).2
        have hsq : |∑ j : Fin m, g j (w j)| ^ 2 = (∑ j : Fin m, g j (w j)) ^ 2 := sq_abs _
        rw [← hsq]
        exact pow_le_pow_left₀ (mul_nonneg chkEps_pos.le hm_pos.le) hlt.le 2)
    have hmem_iff : (fun w : Fin m → ZMod Q =>
        if chkEps * (m : ℝ) < |∑ j : Fin m, (f j (w j) - μ j)| then (1 : ℝ) else 0) =
        fun w => if w ∈ Bad then (1 : ℝ) else 0 := funext fun w => by simp [Bad, g]
    rw [hmem_iff]
    refine hmark.trans ?_
    refine (div_le_div_of_nonneg_right hvar (sq_nonneg _)).trans ?_
    rw [div_le_iff₀ (sq_pos_of_pos (mul_pos chkEps_pos hm_pos))]
    have hm_R : (24576 * 100000000000000 : ℝ) ≤ (m : ℝ) := by
      have : 24576 * 100000000000000 ≤ m := le_trans (Nat.le_succ _) hm_ge
      exact_mod_cast this
    rw [chkEps_eq]
    nlinarith
  have hprod_one : prodExp p (fun _ => (1 : ℝ)) = 1 := by
    have h := prodExp_prod p (fun _ _ => (1 : ℝ))
    simp only [Finset.prod_const_one, mul_one, hp_avg] at h
    exact h
  have hE1 := hcheb (fun j w => Real.logb 2 (p j w)) (fun j => finD Q (x (eBlk j).1))
    (fun _ => rfl) (fun j w => by
      have h1 := abs_logb_finK_le Q (x (eBlk j).1) w
      have h2 := abs_finD_le Q (x (eBlk j).1)
      have h3 := abs_sub (Real.logb 2 (p j w)) (finD Q (x (eBlk j).1))
      linarith)
  have hE2 := hcheb (fun j w => Real.logb 2 (finfStar Q (x (eBlk j).1 + w)))
    (fun j => finA Q (x (eBlk j).1)) (fun _ => rfl) (fun j w => by
      have h1 := abs_logb_finfStar_le Q (x (eBlk j).1 + w)
      have h2 := abs_finA_le Q (x (eBlk j).1)
      have h3 := abs_sub (Real.logb 2 (finfStar Q (x (eBlk j).1 + w))) (finA Q (x (eBlk j).1))
      linarith)
  have hE3 := hcheb (fun j w => Real.logb 2 (fingStar Q w))
    (fun j => finE Q (x (eBlk j).1)) (fun _ => rfl) (fun j w => by
      have h1 := abs_logb_fingStar_le Q w
      have h2 := abs_finE_le Q (x (eBlk j).1)
      have h3 := abs_sub (Real.logb 2 (fingStar Q w)) (finE Q (x (eBlk j).1))
      linarith)
  have hprod_Egood : (1 / 2 : ℝ) ≤ prodExp p (fun w => if w ∈ Egood then (1 : ℝ) else 0) := by
    have hpt : ∀ w : Fin m → ZMod Q,
        (1 : ℝ) ≤ (if w ∈ Egood then (1 : ℝ) else 0) +
          (if chkEps * (m : ℝ) < |∑ j : Fin m, (Real.logb 2 (p j (w j)) -
            finD Q (x (eBlk j).1))| then (1 : ℝ) else 0) +
          (if chkEps * (m : ℝ) < |∑ j : Fin m, (Real.logb 2 (finfStar Q (x (eBlk j).1 + w j)) -
            finA Q (x (eBlk j).1))| then (1 : ℝ) else 0) +
          (if chkEps * (m : ℝ) < |∑ j : Fin m, (Real.logb 2 (fingStar Q (w j)) -
            finE Q (x (eBlk j).1))| then (1 : ℝ) else 0) := fun w => by
      by_cases hw : w ∈ Egood
      · simp only [hw, ↓reduceIte]
        have h1 : (0 : ℝ) ≤ if chkEps * (m : ℝ) < |∑ j : Fin m, (Real.logb 2 (p j (w j)) -
            finD Q (x (eBlk j).1))| then 1 else 0 := by split_ifs <;> norm_num
        have h2 : (0 : ℝ) ≤ if chkEps * (m : ℝ) < |∑ j : Fin m, (Real.logb 2 (finfStar Q
            (x (eBlk j).1 + w j)) - finA Q (x (eBlk j).1))| then 1 else 0 := by
          split_ifs <;> norm_num
        have h3 : (0 : ℝ) ≤ if chkEps * (m : ℝ) < |∑ j : Fin m, (Real.logb 2 (fingStar Q (w j)) -
            finE Q (x (eBlk j).1))| then 1 else 0 := by split_ifs <;> norm_num
        linarith
      · simp only [hw, ↓reduceIte, zero_add]
        simp only [Egood, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le] at hw
        have hnn1 : (0 : ℝ) ≤ if chkEps * (m : ℝ) < |∑ j : Fin m, (Real.logb 2 (p j (w j)) -
            finD Q (x (eBlk j).1))| then 1 else 0 := by split_ifs <;> norm_num
        have hnn2 : (0 : ℝ) ≤ if chkEps * (m : ℝ) < |∑ j : Fin m, (Real.logb 2 (finfStar Q
            (x (eBlk j).1 + w j)) - finA Q (x (eBlk j).1))| then 1 else 0 := by
          split_ifs <;> norm_num
        have hnn3 : (0 : ℝ) ≤ if chkEps * (m : ℝ) < |∑ j : Fin m, (Real.logb 2 (fingStar Q (w j)) -
            finE Q (x (eBlk j).1))| then 1 else 0 := by split_ifs <;> norm_num
        rcases hw with h1 | h2 | h3
        · have hc : chkEps * (m : ℝ) < |∑ j : Fin m, (Real.logb 2 (p j (w j)) -
              finD Q (x (eBlk j).1))| := by
            rw [Finset.sum_sub_distrib]
            exact lt_of_lt_of_le (by linarith) (le_abs_self _)
          simp only [hc, ↓reduceIte] at hnn1 ⊢; linarith
        · have hc : chkEps * (m : ℝ) <
              |∑ j : Fin m, (Real.logb 2 (finfStar Q (x (eBlk j).1 + w j)) -
                finA Q (x (eBlk j).1))| := by
            rw [Finset.sum_sub_distrib]
            exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
          simp only [hc, ↓reduceIte] at hnn2 ⊢; linarith
        · have hc : chkEps * (m : ℝ) < |∑ j : Fin m, (Real.logb 2 (fingStar Q (w j)) -
              finE Q (x (eBlk j).1))| := by
            rw [Finset.sum_sub_distrib]
            exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
          simp only [hc, ↓reduceIte] at hnn3 ⊢; linarith
    have hsum_le : prodExp p (fun _ => (1 : ℝ)) ≤
        prodExp p (fun w => if w ∈ Egood then (1 : ℝ) else 0) +
        prodExp p (fun w => if chkEps * (m : ℝ) < |∑ j : Fin m, (Real.logb 2 (p j (w j)) -
          finD Q (x (eBlk j).1))| then 1 else 0) +
        prodExp p (fun w => if chkEps * (m : ℝ) < |∑ j : Fin m, (Real.logb 2 (finfStar Q
          (x (eBlk j).1 + w j)) - finA Q (x (eBlk j).1))| then 1 else 0) +
        prodExp p (fun w => if chkEps * (m : ℝ) < |∑ j : Fin m, (Real.logb 2 (fingStar Q (w j)) -
          finE Q (x (eBlk j).1))| then 1 else 0) := by
      simp_rw [prodExp_def]
      simp_rw [← Finset.sum_add_distrib, ← mul_add]
      refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hpt w) ?_
      exact Finset.prod_nonneg fun j _ => div_nonneg (hp_pos j (w j)).le (Nat.cast_nonneg Q)
    linarith
  have hcom := change_of_measure_lower_bound hp_pos Egood
    (D_cap := patD n π r + 2 * chkEps * (m : ℝ))
    (fun w hw => by
      have h1 := (Finset.mem_filter.mp hw).2.1
      have h2 : D_r ≤ patD n π r + chkEps * (m : ℝ) := by rw [hDr_eq]; exact happrox.2.1
      linarith)
  have hunif_Egood : (1 / 2 : ℝ) * (2 : ℝ) ^ (-(patD n π r + 2 * chkEps * (m : ℝ))) ≤
      unifProb (fun w : Fin m → ZMod Q => w ∈ Egood) := by
    rw [unifProb_eq_unifAvg, unifAvg_eq_unifExp]
    have hnn : 0 ≤ (2 : ℝ) ^ (-(patD n π r + 2 * chkEps * (m : ℝ))) :=
      (Real.rpow_pos_of_pos (by norm_num) _).le
    calc
      (1 / 2 : ℝ) * (2 : ℝ) ^ (-(patD n π r + 2 * chkEps * (m : ℝ)))
          = (2 : ℝ) ^ (-(patD n π r + 2 * chkEps * (m : ℝ))) * (1 / 2 : ℝ) := mul_comm _ _
      _ ≤ (2 : ℝ) ^ (-(patD n π r + 2 * chkEps * (m : ℝ))) *
            prodExp p (fun w => if w ∈ Egood then (1 : ℝ) else 0) :=
          mul_le_mul_of_nonneg_left hprod_Egood hnn
      _ ≤ unifExp (fun w => if w ∈ Egood then (1 : ℝ) else 0) := hcom
  refine hunif_Egood.trans ?_
  have htrans : unifProb (fun w : Fin m → ZMod Q => w ∈ Egood) =
      unifProb (fun u : Fin m → ZMod Q => (fun j => u j - sL j) ∈ Egood) :=
    (unifProb_equiv (Equiv.subRight sL) (fun w => w ∈ Egood)).symm
  rw [htrans, ← unifProb_restrict_finset (chkBlk n r)
    (fun u : Fin m → ZMod Q => (fun j => u j - sL j) ∈ Egood) eBlk]
  refine unifProb_mono fun θrow hθ => ?_
  have hmem := (Finset.mem_filter.mp hθ).2
  constructor
  · unfold passBlockA
    rw [hsum_blk]
    have hrew : ∀ j : Fin m,
        Real.logb 2 (finfStar Q (φ (eBlk j).1 +
          GS.FG.angle (GS.hMap (chkSplitS n π) h) (b (eBlk j).1) + θrow (eBlk j).1)) =
        Real.logb 2 (finfStar Q (x (eBlk j).1 + (θrow (eBlk j).1 - sL j))) := fun j => by
      rw [hshift_eq θrow j]
    simp_rw [hrew]
    have hA_le : patA n π r ≤ A_r := by rw [hAr_eq]; exact happrox.2.2.1
    linarith [hmem.2.1]
  · unfold passBlockB
    rw [hsum_blk]
    have hE_le : patE n π r ≤ E_r := by rw [hEr_eq]; exact happrox.2.2.2.2.1
    linarith [hmem.2.2]

/-- Global Phase 5 coverage failure probability across ALL patterns `π : ChkPat` and ALL
frequencies `k : G` (for fixed `φ`, averaged over `θ`). -/
theorem checksum_coverage_fail_prob_le (GS : GroupSplit G Q) (b : Fin n → G) (φ : Fin n → ZMod Q)
    (hn : chkBBlk * (24576 * 100000000000000 + 1) ≤ n)
    (hS : ∀ π : ChkPat, chkSplitS n π ≤ GS.maxS) :
    unifProb (fun θ : Fin (chkMaxBlockShifts n) → Fin n → ZMod Q =>
        ∃ π : ChkPat, ∃ k : G,
          patternOf (shiftedAngle GS.FG b φ k) = π ∧ chkMu GS b φ θ π k = 0) ≤
      (Fintype.card ChkPat : ℝ) * (chkBBlk : ℝ) * (Fintype.card G : ℝ) *
        Real.exp (-2 * (n : ℝ)) := by
  classical
  refine (unifProb_exists_le _).trans ?_
  have hpat : ∀ π : ChkPat,
      unifProb (fun θ : Fin (chkMaxBlockShifts n) → Fin n → ZMod Q =>
        ∃ k : G, patternOf (shiftedAngle GS.FG b φ k) = π ∧ chkMu GS b φ θ π k = 0) ≤
      (chkBBlk : ℝ) * (Fintype.card G : ℝ) * Real.exp (-2 * (n : ℝ)) := fun π => by
    refine (unifProb_exists_le _).trans ?_
    have hk_bd : ∀ k : G,
        unifProb (fun θ : Fin (chkMaxBlockShifts n) → Fin n → ZMod Q =>
          patternOf (shiftedAngle GS.FG b φ k) = π ∧ chkMu GS b φ θ π k = 0) ≤
        (chkBBlk : ℝ) * Real.exp (-2 * (n : ℝ)) := fun k => by
      by_cases hpatk : patternOf (shiftedAngle GS.FG b φ k) = π
      · set hl := GS.canonRepr (chkSplitS n π) (chkSplitS_pos n π) (hS π) k
        have hhl : GS.hMap (chkSplitS n π) hl.1 + GS.lMap (chkSplitS n π) hl.2 = k :=
          GS.canonRepr_spec _ _ _ k
        have hsub : ∀ θ : Fin (chkMaxBlockShifts n) → Fin n → ZMod Q,
            (patternOf (shiftedAngle GS.FG b φ k) = π ∧ chkMu GS b φ θ π k = 0) →
            ∃ r : Fin chkBBlk, ∀ j : Fin (chkBlockShifts n π r),
              ¬ (passBlockA GS b φ π r (θ ⟨j.val, lt_of_lt_of_le j.isLt
                  (chkBlockShifts_le_max n π r)⟩) hl.1 ∧
                passBlockB GS b π r (θ ⟨j.val, lt_of_lt_of_le j.isLt
                  (chkBlockShifts_le_max n π r)⟩) hl.2) := by
          intro θ ⟨_, hmu0⟩
          by_contra hall
          push Not at hall
          let ν : ChkBkt n π := fun r => Classical.choose (hall r.1)
          have hν_spec : ∀ r : {r : Fin chkBBlk // r ∈ chkActiveBlocks n π},
              passBlockA GS b φ π r.1
                (θ ⟨(ν r).val, lt_of_lt_of_le (ν r).isLt (chkBlockShifts_le_max n π r.1)⟩) hl.1 ∧
              passBlockB GS b π r.1
                (θ ⟨(ν r).val, lt_of_lt_of_le (ν r).isLt (chkBlockShifts_le_max n π r.1)⟩) hl.2 :=
            fun r => Classical.choose_spec (hall r.1)
          have hmem_match : (⟨ν, hl⟩ : Σ _ν : ChkBkt n π,
              GS.splitH (chkSplitS n π) × GS.splitL (chkSplitS n π)) ∈ chkMatchSet GS b φ θ π := by
            unfold chkMatchSet
            refine Finset.mem_sigma.mpr ⟨Finset.mem_univ ν, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
            · exact (mem_chkListA_iff GS b φ θ π ν hl.1).mpr fun r => (hν_spec r).1
            · exact (mem_chkListB_iff GS b θ π ν hl.2).mpr fun r => (hν_spec r).2
          have hmem_filt : (⟨ν, hl⟩ : Σ _ν : ChkBkt n π,
              GS.splitH (chkSplitS n π) × GS.splitL (chkSplitS n π)) ∈
              (chkMatchSet GS b φ θ π).filter (fun m => chkComb GS π m = k) :=
            Finset.mem_filter.mpr ⟨hmem_match, hhl⟩
          have hpos : 0 < chkMu GS b φ θ π k := Finset.card_pos.mpr ⟨_, hmem_filt⟩
          omega
        refine (unifProb_mono hsub).trans ((unifProb_exists_le _).trans ?_)
        have hr_bd : ∀ r : Fin chkBBlk,
            unifProb (fun θ : Fin (chkMaxBlockShifts n) → Fin n → ZMod Q =>
              ∀ j : Fin (chkBlockShifts n π r),
                ¬ (passBlockA GS b φ π r (θ ⟨j.val, lt_of_lt_of_le j.isLt
                    (chkBlockShifts_le_max n π r)⟩) hl.1 ∧
                  passBlockB GS b π r (θ ⟨j.val, lt_of_lt_of_le j.isLt
                    (chkBlockShifts_le_max n π r)⟩) hl.2)) ≤
              Real.exp (-2 * (n : ℝ)) := fun r => by
          rw [unifProb_restrict_rows (chkBlockShifts_le_max n π r)
            (fun θs : Fin (chkBlockShifts n π r) → Fin n → ZMod Q =>
              ∀ j : Fin (chkBlockShifts n π r),
                ¬ (passBlockA GS b φ π r (θs j) hl.1 ∧ passBlockB GS b π r (θs j) hl.2))]
          have hp0 := block_hit_prob_ge GS b φ hn hpatk hhl r
          have hexp := unifProb_forall_pi_exp_le (chkBlockShifts n π r)
            (fun θrow : Fin n → ZMod Q =>
              passBlockA GS b φ π r θrow hl.1 ∧ passBlockB GS b π r θrow hl.2) hp0
          refine hexp.trans (Real.exp_le_exp.mpr ?_)
          have hM_ge := chkBlockShifts_ge_real n π r
          have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (patD n π r + 2 * chkEps *
              ((chkBlk n r).card : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
          have hmul : 2 * (n : ℝ) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(patD n π r + 2 * chkEps *
              ((chkBlk n r).card : ℝ))) * (chkBlockShifts n π r : ℝ) := by
            calc
              2 * (n : ℝ) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(patD n π r + 2 * chkEps *
                  ((chkBlk n r).card : ℝ))) * (4 * (n : ℝ) * (2 : ℝ) ^ (patD n π r + 2 * chkEps *
                  ((chkBlk n r).card : ℝ))) := by
                rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
                field_simp [hpow_pos.ne']; ring
              _ ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(patD n π r + 2 * chkEps *
                  ((chkBlk n r).card : ℝ))) * (chkBlockShifts n π r : ℝ) :=
                mul_le_mul_of_nonneg_left hM_ge (by positivity)
          linarith
        calc
          ∑ r : Fin chkBBlk, _ ≤ ∑ _r : Fin chkBBlk, Real.exp (-2 * (n : ℝ)) :=
            Finset.sum_le_sum fun r _ => hr_bd r
          _ = (chkBBlk : ℝ) * Real.exp (-2 * (n : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      · have hz : unifProb (fun θ : Fin (chkMaxBlockShifts n) → Fin n → ZMod Q =>
            patternOf (shiftedAngle GS.FG b φ k) = π ∧ chkMu GS b φ θ π k = 0) = 0 :=
          (unifProb_congr fun _ => ⟨fun h => absurd h.1 hpatk, False.elim⟩).trans unifProb_false
        rw [hz]; positivity
    calc
      ∑ k : G, _ ≤ ∑ _k : G, (chkBBlk : ℝ) * Real.exp (-2 * (n : ℝ)) :=
        Finset.sum_le_sum fun k _ => hk_bd k
      _ = (chkBBlk : ℝ) * (Fintype.card G : ℝ) * Real.exp (-2 * (n : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  calc
    ∑ π : ChkPat, _ ≤ ∑ _π : ChkPat,
        (chkBBlk : ℝ) * (Fintype.card G : ℝ) * Real.exp (-2 * (n : ℝ)) :=
      Finset.sum_le_sum fun π _ => hpat π
    _ = (Fintype.card ChkPat : ℝ) * (chkBBlk : ℝ) * (Fintype.card G : ℝ) *
          Real.exp (-2 * (n : ℝ)) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-! ### Part 4: Exact Expected List & Match-Set Size Bounds -/

/-- Classical indicator `1_P : ℝ` with fixed `Classical.propDecidable` instance. -/
private noncomputable def propInd (P : Prop) : ℝ :=
  @ite ℝ P (Classical.propDecidable P) 1 0

private lemma propInd_eq_of_iff {P Q : Prop} (h : P ↔ Q) : propInd P = propInd Q := by
  unfold propInd
  by_cases hp : P
  · simp only [hp, h.mp hp, ↓reduceIte]
  · simp only [hp, mt h.mpr hp, ↓reduceIte]

private lemma block_union_prod_indicator_le (R : Finset (Fin chkBBlk))
    (f : Fin n → ℝ) (hf_pos : ∀ i, 0 < f i) (thr : Fin chkBBlk → ℝ) :
    propInd (∀ r ∈ R, thr r ≤ ∑ i ∈ chkBlk n r, Real.logb 2 (f i)) ≤
      (2 : ℝ) ^ (-(∑ r ∈ R, thr r)) *
        ∏ i : Fin n, (open scoped Classical in if ∃ r ∈ R, i ∈ chkBlk n r then f i else 1) := by
  classical
  have hprod_eq :
      ∏ i : Fin n, (open scoped Classical in if ∃ r ∈ R, i ∈ chkBlk n r then f i else 1) =
      ∏ r ∈ R, ∏ i ∈ chkBlk n r, f i := by
    rw [← Finset.prod_filter]
    have hset : Finset.univ.filter (fun i : Fin n => ∃ r ∈ R, i ∈ chkBlk n r) =
        R.biUnion (chkBlk n) := by
      ext i; simp
    rw [hset, Finset.prod_biUnion (fun r₁ _ r₂ _ hne => chkBlk_disjoint n (Finset.mem_univ _)
      (Finset.mem_univ _) hne)]
  rw [hprod_eq]
  have hprod_pos : ∀ r ∈ R, 0 < ∏ i ∈ chkBlk n r, f i := fun r _ =>
    Finset.prod_pos fun i _ => hf_pos i
  unfold propInd
  split_ifs with h
  · have hlog : ∀ r ∈ R, (2 : ℝ) ^ (thr r) ≤ ∏ i ∈ chkBlk n r, f i := fun r hr => by
      have hprod_rpow : ∏ i ∈ chkBlk n r, f i =
          (2 : ℝ) ^ (∑ i ∈ chkBlk n r, Real.logb 2 (f i)) := by
        rw [Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
        refine Finset.prod_congr rfl fun i _ => ?_
        exact (Real.rpow_logb (by norm_num) (by norm_num) (hf_pos i)).symm
      rw [hprod_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (h r hr)
    have hprod_ge : (2 : ℝ) ^ (∑ r ∈ R, thr r) ≤ ∏ r ∈ R, ∏ i ∈ chkBlk n r, f i := by
      rw [Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact finset_prod_le_prod_of_nonneg R _ _
        (fun _ _ => (Real.rpow_pos_of_pos (by norm_num) _).le) hlog
    have hnn : 0 ≤ (2 : ℝ) ^ (-(∑ r ∈ R, thr r)) := (Real.rpow_pos_of_pos (by norm_num) _).le
    calc
      (1 : ℝ) = (2 : ℝ) ^ (-(∑ r ∈ R, thr r)) * (2 : ℝ) ^ (∑ r ∈ R, thr r) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel, Real.rpow_zero]
      _ ≤ (2 : ℝ) ^ (-(∑ r ∈ R, thr r)) * ∏ r ∈ R, ∏ i ∈ chkBlk n r, f i :=
        mul_le_mul_of_nonneg_left hprod_ge hnn
  · exact mul_nonneg (Real.rpow_pos_of_pos (by norm_num) _).le
      (Finset.prod_nonneg fun r hr => (hprod_pos r hr).le)

private noncomputable def rowOfBkt {n : ℕ} {π : ChkPat} (ν : ChkBkt n π) (i : Fin n) :
    Fin (chkMaxBlockShifts n) :=
  let r : Fin chkBBlk := ⟨i.val % chkBBlk, Nat.mod_lt _ chkBBlk_pos⟩
  if hr : r ∈ chkActiveBlocks n π then
    ⟨(ν ⟨r, hr⟩).val, lt_of_lt_of_le (ν ⟨r, hr⟩).isLt (chkBlockShifts_le_max n π r)⟩
  else
    ⟨0, chkMaxBlockShifts_pos n⟩

private lemma rowOfBkt_eq {n : ℕ} {π : ChkPat} (ν : ChkBkt n π)
    (r : {r : Fin chkBBlk // r ∈ chkActiveBlocks n π}) {i : Fin n} (hi : i ∈ chkBlk n r.1) :
    rowOfBkt ν i = ⟨(ν r).val, lt_of_lt_of_le (ν r).isLt (chkBlockShifts_le_max n π r.1)⟩ := by
  have hmod : i.val % chkBBlk = r.1.val := mem_chkBlk_iff.mp hi
  have hr_eq : (⟨i.val % chkBBlk, Nat.mod_lt _ chkBBlk_pos⟩ : Fin chkBBlk) = r.1 :=
    Fin.ext hmod
  unfold rowOfBkt
  dsimp only
  split_ifs with hr
  · congr 1
    exact congrArg (fun x => (ν x).val) (Subtype.ext hr_eq)
  · exfalso; exact hr (hr_eq ▸ r.2)

private lemma ite_one_zero_congr {P Q : Prop} {dp : Decidable P} {dq : Decidable Q} (h : P ↔ Q) :
    @ite ℝ P dp 1 0 = @ite ℝ Q dq 1 0 := by
  cases dp <;> cases dq <;> simp_all

private lemma chkListA_card_eq (GS : GroupSplit G Q) (b : Fin n → G) (φ : Fin n → ZMod Q)
    (θ : Fin (chkMaxBlockShifts n) → Fin n → ZMod Q) (π : ChkPat) (ν : ChkBkt n π) :
    let _ := GS.instFintypeH (chkSplitS n π)
    ((chkListA GS b φ θ π ν).card : ℝ) =
      ∑ h : GS.splitH (chkSplitS n π),
        propInd (∀ r ∈ chkActiveBlocks n π,
          patA n π r - chkEps * ((chkBlk n r).card : ℝ) ≤
          ∑ i ∈ chkBlk n r, Real.logb 2 (finfStar Q
            (φ i + GS.FG.angle (GS.hMap (chkSplitS n π) h) (b i) + θ (rowOfBkt ν i) i))) := by
  let _ := GS.instFintypeH (chkSplitS n π)
  unfold chkListA
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  have hiff : (∀ r : {r // r ∈ chkActiveBlocks n π},
      passBlockA GS b φ π r.1
        (θ ⟨(ν r).val, lt_of_lt_of_le (ν r).isLt (chkBlockShifts_le_max n π r.1)⟩) h) ↔
      (∀ r ∈ chkActiveBlocks n π,
        patA n π r - chkEps * ((chkBlk n r).card : ℝ) ≤
        ∑ i ∈ chkBlk n r, Real.logb 2 (finfStar Q
          (φ i + GS.FG.angle (GS.hMap (chkSplitS n π) h) (b i) + θ (rowOfBkt ν i) i))) := by
    constructor
    · intro h1 r hr
      refine (h1 ⟨r, hr⟩).trans_eq (Finset.sum_congr rfl fun i hi => ?_)
      rw [rowOfBkt_eq ν ⟨r, hr⟩ hi]
    · intro h2 ⟨r, hr⟩
      refine (h2 r hr).trans_eq (Finset.sum_congr rfl fun i hi => ?_)
      rw [rowOfBkt_eq ν ⟨r, hr⟩ hi]
  unfold propInd
  rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  exact ite_one_zero_congr hiff

private lemma chkListB_card_eq (GS : GroupSplit G Q) (b : Fin n → G)
    (θ : Fin (chkMaxBlockShifts n) → Fin n → ZMod Q) (π : ChkPat) (ν : ChkBkt n π) :
    let _ := GS.instFintypeL (chkSplitS n π)
    ((chkListB GS b θ π ν).card : ℝ) =
      ∑ l : GS.splitL (chkSplitS n π),
        propInd (∀ r ∈ chkActiveBlocks n π,
          patE n π r - chkEps * ((chkBlk n r).card : ℝ) ≤
          ∑ i ∈ chkBlk n r, Real.logb 2 (fingStar Q
            (θ (rowOfBkt ν i) i - GS.FG.angle (GS.lMap (chkSplitS n π) l) (b i)))) := by
  let _ := GS.instFintypeL (chkSplitS n π)
  unfold chkListB
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hiff : (∀ r : {r // r ∈ chkActiveBlocks n π},
      passBlockB GS b π r.1
        (θ ⟨(ν r).val, lt_of_lt_of_le (ν r).isLt (chkBlockShifts_le_max n π r.1)⟩) l) ↔
      (∀ r ∈ chkActiveBlocks n π,
        patE n π r - chkEps * ((chkBlk n r).card : ℝ) ≤
        ∑ i ∈ chkBlk n r, Real.logb 2 (fingStar Q
          (θ (rowOfBkt ν i) i - GS.FG.angle (GS.lMap (chkSplitS n π) l) (b i)))) := by
    constructor
    · intro h1 r hr
      refine (h1 ⟨r, hr⟩).trans_eq (Finset.sum_congr rfl fun i hi => ?_)
      rw [rowOfBkt_eq ν ⟨r, hr⟩ hi]
    · intro h2 ⟨r, hr⟩
      refine (h2 r hr).trans_eq (Finset.sum_congr rfl fun i hi => ?_)
      rw [rowOfBkt_eq ν ⟨r, hr⟩ hi]
  unfold propInd
  rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  exact ite_one_zero_congr hiff

private lemma unifExp_subset_prod_eq_one (R : Finset (Fin chkBBlk))
    (g : Fin n → ZMod Q → ℝ) (hg : ∀ i, (∑ w : ZMod Q, g i w) / (Q : ℝ) = 1) :
    unifExp (fun v : Fin n → ZMod Q =>
      ∏ i : Fin n, (open scoped Classical in
        if ∃ r ∈ R, i ∈ chkBlk n r then g i (v i) else 1)) = 1 := by
  classical
  rw [unifExp_prod (h := fun i w => if ∃ r ∈ R, i ∈ chkBlk n r then g i w else 1)]
  refine Finset.prod_eq_one fun i _ => ?_
  by_cases hi : ∃ r ∈ R, i ∈ chkBlk n r
  · simp only [hi, ↓reduceIte]; exact hg i
  · simp only [hi, ↓reduceIte, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
      mul_one]
    exact div_self (Nat.cast_ne_zero.mpr (NeZero.ne Q))

private lemma unifAvg_block_indicator_le (R : Finset (Fin chkBBlk))
    (g : Fin n → ZMod Q → ℝ) (hg_pos : ∀ i w, 0 < g i w)
    (hg_avg : ∀ i, (∑ w : ZMod Q, g i w) / (Q : ℝ) = 1)
    (thr : Fin chkBBlk → ℝ) :
    unifAvg (fun v : Fin n → ZMod Q =>
      propInd (∀ r ∈ R, thr r ≤ ∑ i ∈ chkBlk n r, Real.logb 2 (g i (v i)))) ≤
    (2 : ℝ) ^ (-(∑ r ∈ R, thr r)) := by
  have hpt : ∀ v : Fin n → ZMod Q,
      propInd (∀ r ∈ R, thr r ≤ ∑ i ∈ chkBlk n r, Real.logb 2 (g i (v i))) ≤
      (2 : ℝ) ^ (-(∑ r ∈ R, thr r)) *
        ∏ i : Fin n, (open scoped Classical in
          if ∃ r ∈ R, i ∈ chkBlk n r then g i (v i) else 1) := fun v =>
    block_union_prod_indicator_le R (fun i => g i (v i)) (fun i => hg_pos i (v i)) thr
  refine (unifAvg_le_of_pointwise hpt).trans ?_
  rw [unifAvg_mul_left, unifAvg_eq_unifExp, unifExp_subset_prod_eq_one R g hg_avg, mul_one]

private lemma expected_single_listA_over_theta (GS : GroupSplit G Q) (b : Fin n → G)
    (φ : Fin n → ZMod Q) (π : ChkPat) (ν : ChkBkt n π) :
    let _ := GS.instFintypeH (chkSplitS n π)
    unifAvg (fun θ : Fin (chkMaxBlockShifts n) → Fin n → ZMod Q =>
        ((chkListA GS b φ θ π ν).card : ℝ)) ≤
      (Fintype.card (GS.splitH (chkSplitS n π)) : ℝ) *
        (2 : ℝ) ^ (-(∑ r ∈ chkActiveBlocks n π,
          (patA n π r - chkEps * ((chkBlk n r).card : ℝ)))) := by
  let _ := GS.instFintypeH (chkSplitS n π)
  simp_rw [chkListA_card_eq GS b φ _ π ν]
  rw [unifAvg_sum]
  have hh_bd : ∀ h : GS.splitH (chkSplitS n π),
      unifAvg (fun θ : Fin (chkMaxBlockShifts n) → Fin n → ZMod Q =>
        propInd (∀ r ∈ chkActiveBlocks n π,
          patA n π r - chkEps * ((chkBlk n r).card : ℝ) ≤
          ∑ i ∈ chkBlk n r, Real.logb 2 (finfStar Q
            (φ i + GS.FG.angle (GS.hMap (chkSplitS n π) h) (b i) + θ (rowOfBkt ν i) i)))) ≤
      (2 : ℝ) ^ (-(∑ r ∈ chkActiveBlocks n π,
        (patA n π r - chkEps * ((chkBlk n r).card : ℝ)))) := fun h => by
    rw [unifAvg_selectRow (chkMaxBlockShifts_pos n) (rowOfBkt ν)
      (fun θ₀ : Fin n → ZMod Q =>
        propInd (∀ r ∈ chkActiveBlocks n π,
          patA n π r - chkEps * ((chkBlk n r).card : ℝ) ≤
          ∑ i ∈ chkBlk n r, Real.logb 2 (finfStar Q
            (φ i + GS.FG.angle (GS.hMap (chkSplitS n π) h) (b i) + θ₀ i))))]
    exact unifAvg_block_indicator_le (chkActiveBlocks n π)
      (fun i w => finfStar Q (φ i + GS.FG.angle (GS.hMap (chkSplitS n π) h) (b i) + w))
      (fun _ _ => finfStar_pos Q _)
      (fun i => by
        rw [Fintype.sum_equiv (Equiv.addLeft (φ i +
          GS.FG.angle (GS.hMap (chkSplitS n π) h) (b i)))
          (fun w => finfStar Q (φ i + GS.FG.angle (GS.hMap (chkSplitS n π) h) (b i) + w))
          (fun w => finfStar Q w) (fun _ => rfl)]
        exact finfStar_avg Q)
      (fun r => patA n π r - chkEps * ((chkBlk n r).card : ℝ))
  calc
    ∑ h : GS.splitH (chkSplitS n π), _
        ≤ ∑ _h : GS.splitH (chkSplitS n π), _ := Finset.sum_le_sum fun h _ => hh_bd h
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma expected_single_listA_over_phi (GS : GroupSplit G Q) (b : Fin n → G)
    (θ : Fin (chkMaxBlockShifts n) → Fin n → ZMod Q) (π : ChkPat) (ν : ChkBkt n π) :
    let _ := GS.instFintypeH (chkSplitS n π)
    unifAvg (fun φ : Fin n → ZMod Q => ((chkListA GS b φ θ π ν).card : ℝ)) ≤
      (Fintype.card (GS.splitH (chkSplitS n π)) : ℝ) *
        (2 : ℝ) ^ (-(∑ r ∈ chkActiveBlocks n π,
          (patA n π r - chkEps * ((chkBlk n r).card : ℝ)))) := by
  let _ := GS.instFintypeH (chkSplitS n π)
  simp_rw [chkListA_card_eq GS b _ θ π ν]
  rw [unifAvg_sum]
  have hh_bd : ∀ h : GS.splitH (chkSplitS n π),
      unifAvg (fun φ : Fin n → ZMod Q =>
        propInd (∀ r ∈ chkActiveBlocks n π,
          patA n π r - chkEps * ((chkBlk n r).card : ℝ) ≤
          ∑ i ∈ chkBlk n r, Real.logb 2 (finfStar Q
            (φ i + GS.FG.angle (GS.hMap (chkSplitS n π) h) (b i) + θ (rowOfBkt ν i) i)))) ≤
      (2 : ℝ) ^ (-(∑ r ∈ chkActiveBlocks n π,
        (patA n π r - chkEps * ((chkBlk n r).card : ℝ)))) := fun h => by
    exact unifAvg_block_indicator_le (chkActiveBlocks n π)
      (fun i w => finfStar Q (w + GS.FG.angle (GS.hMap (chkSplitS n π) h) (b i) +
        θ (rowOfBkt ν i) i))
      (fun _ _ => finfStar_pos Q _)
      (fun i => by
        have hassoc : ∀ w : ZMod Q,
            w + GS.FG.angle (GS.hMap (chkSplitS n π) h) (b i) + θ (rowOfBkt ν i) i =
            w + (GS.FG.angle (GS.hMap (chkSplitS n π) h) (b i) + θ (rowOfBkt ν i) i) :=
          fun w => add_assoc _ _ _
        simp_rw [hassoc]
        rw [Fintype.sum_equiv (Equiv.addRight
          (GS.FG.angle (GS.hMap (chkSplitS n π) h) (b i) + θ (rowOfBkt ν i) i))
          (fun w => finfStar Q (w + (GS.FG.angle (GS.hMap (chkSplitS n π) h) (b i) +
            θ (rowOfBkt ν i) i))) (fun w => finfStar Q w) (fun _ => rfl)]
        exact finfStar_avg Q)
      (fun r => patA n π r - chkEps * ((chkBlk n r).card : ℝ))
  calc
    ∑ h : GS.splitH (chkSplitS n π), _
        ≤ ∑ _h : GS.splitH (chkSplitS n π), _ := Finset.sum_le_sum fun h _ => hh_bd h
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma expected_single_listB_over_theta (GS : GroupSplit G Q) (b : Fin n → G)
    (π : ChkPat) (ν : ChkBkt n π) :
    let _ := GS.instFintypeL (chkSplitS n π)
    unifAvg (fun θ : Fin (chkMaxBlockShifts n) → Fin n → ZMod Q =>
        ((chkListB GS b θ π ν).card : ℝ)) ≤
      (Fintype.card (GS.splitL (chkSplitS n π)) : ℝ) *
        (2 : ℝ) ^ (-(∑ r ∈ chkActiveBlocks n π,
          (patE n π r - chkEps * ((chkBlk n r).card : ℝ)))) := by
  let _ := GS.instFintypeL (chkSplitS n π)
  simp_rw [chkListB_card_eq GS b _ π ν]
  rw [unifAvg_sum]
  have hl_bd : ∀ l : GS.splitL (chkSplitS n π),
      unifAvg (fun θ : Fin (chkMaxBlockShifts n) → Fin n → ZMod Q =>
        propInd (∀ r ∈ chkActiveBlocks n π,
          patE n π r - chkEps * ((chkBlk n r).card : ℝ) ≤
          ∑ i ∈ chkBlk n r, Real.logb 2 (fingStar Q
            (θ (rowOfBkt ν i) i - GS.FG.angle (GS.lMap (chkSplitS n π) l) (b i))))) ≤
      (2 : ℝ) ^ (-(∑ r ∈ chkActiveBlocks n π,
        (patE n π r - chkEps * ((chkBlk n r).card : ℝ)))) := fun l => by
    rw [unifAvg_selectRow (chkMaxBlockShifts_pos n) (rowOfBkt ν)
      (fun θ₀ : Fin n → ZMod Q =>
        propInd (∀ r ∈ chkActiveBlocks n π,
          patE n π r - chkEps * ((chkBlk n r).card : ℝ) ≤
          ∑ i ∈ chkBlk n r, Real.logb 2 (fingStar Q
            (θ₀ i - GS.FG.angle (GS.lMap (chkSplitS n π) l) (b i)))))]
    exact unifAvg_block_indicator_le (chkActiveBlocks n π)
      (fun i w => fingStar Q (w - GS.FG.angle (GS.lMap (chkSplitS n π) l) (b i)))
      (fun _ _ => fingStar_pos Q _)
      (fun i => by
        rw [Fintype.sum_equiv (Equiv.subRight (GS.FG.angle (GS.lMap (chkSplitS n π) l) (b i)))
          (fun w => fingStar Q (w - GS.FG.angle (GS.lMap (chkSplitS n π) l) (b i)))
          (fun w => fingStar Q w) (fun _ => rfl)]
        exact fingStar_avg Q)
      (fun r => patE n π r - chkEps * ((chkBlk n r).card : ℝ))
  calc
    ∑ l : GS.splitL (chkSplitS n π), _
        ≤ ∑ _l : GS.splitL (chkSplitS n π), _ := Finset.sum_le_sum fun l _ => hl_bd l
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Expected total left bucket size `E_θ[∑_ν |A_ν|]` for fixed `φ` and pattern `π`. -/
theorem expected_listA_le (GS : GroupSplit G Q) (b : Fin n → G) (φ : Fin n → ZMod Q)
    (π : ChkPat) :
    let _ := GS.instFintypeH (chkSplitS n π)
    unifAvg (fun θ : Fin (chkMaxBlockShifts n) → Fin n → ZMod Q =>
        ∑ ν : ChkBkt n π, ((chkListA GS b φ θ π ν).card : ℝ)) ≤
      (Fintype.card (ChkBkt n π) : ℝ) * (Fintype.card (GS.splitH (chkSplitS n π)) : ℝ) *
        (2 : ℝ) ^ (-(∑ r ∈ chkActiveBlocks n π,
          (patA n π r - chkEps * ((chkBlk n r).card : ℝ)))) := by
  let _ := GS.instFintypeH (chkSplitS n π)
  rw [unifAvg_sum]
  calc
    ∑ ν : ChkBkt n π, _
        ≤ ∑ _ν : ChkBkt n π, _ :=
          Finset.sum_le_sum fun ν _ => expected_single_listA_over_theta GS b φ π ν
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

/-- Expected total right bucket size `E_θ[∑_ν |B_ν|]` for pattern `π`. -/
theorem expected_listB_le (GS : GroupSplit G Q) (b : Fin n → G) (π : ChkPat) :
    let _ := GS.instFintypeL (chkSplitS n π)
    unifAvg (fun θ : Fin (chkMaxBlockShifts n) → Fin n → ZMod Q =>
        ∑ ν : ChkBkt n π, ((chkListB GS b θ π ν).card : ℝ)) ≤
      (Fintype.card (ChkBkt n π) : ℝ) * (Fintype.card (GS.splitL (chkSplitS n π)) : ℝ) *
        (2 : ℝ) ^ (-(∑ r ∈ chkActiveBlocks n π,
          (patE n π r - chkEps * ((chkBlk n r).card : ℝ)))) := by
  let _ := GS.instFintypeL (chkSplitS n π)
  rw [unifAvg_sum]
  calc
    ∑ ν : ChkBkt n π, _
        ≤ ∑ _ν : ChkBkt n π, _ :=
          Finset.sum_le_sum fun ν _ => expected_single_listB_over_theta GS b π ν
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

/-- Expected match-set size `E_{φ, θ}[|matchSet_π|]` over joint uniform `(φ, θ)`. -/
theorem expected_matchSet_le (GS : GroupSplit G Q) (b : Fin n → G) (π : ChkPat) :
    let _ := GS.instFintypeH (chkSplitS n π)
    let _ := GS.instFintypeL (chkSplitS n π)
    unifAvg (fun p : (Fin n → ZMod Q) × (Fin (chkMaxBlockShifts n) → Fin n → ZMod Q) =>
        ((chkMatchSet GS b p.1 p.2 π).card : ℝ)) ≤
      (Fintype.card (ChkBkt n π) : ℝ) *
        (Fintype.card (GS.splitH (chkSplitS n π)) : ℝ) *
        (Fintype.card (GS.splitL (chkSplitS n π)) : ℝ) *
        (2 : ℝ) ^ (-(∑ r ∈ chkActiveBlocks n π,
          (patA n π r + patE n π r - 2 * chkEps * ((chkBlk n r).card : ℝ)))) := by
  let _ := GS.instFintypeH (chkSplitS n π)
  let _ := GS.instFintypeL (chkSplitS n π)
  have hcard_eq : ∀ (p : (Fin n → ZMod Q) × (Fin (chkMaxBlockShifts n) → Fin n → ZMod Q)),
      ((chkMatchSet GS b p.1 p.2 π).card : ℝ) =
      ∑ ν : ChkBkt n π, ((chkListA GS b p.1 p.2 π ν).card : ℝ) *
        ((chkListB GS b p.2 π ν).card : ℝ) := fun p => by
    rw [chkMatchSet_card]; push_cast; rfl
  simp_rw [hcard_eq]
  rw [unifAvg_sum]
  have hν_bd : ∀ ν : ChkBkt n π,
      unifAvg (fun p : (Fin n → ZMod Q) × (Fin (chkMaxBlockShifts n) → Fin n → ZMod Q) =>
        ((chkListA GS b p.1 p.2 π ν).card : ℝ) * ((chkListB GS b p.2 π ν).card : ℝ)) ≤
      (Fintype.card (GS.splitH (chkSplitS n π)) : ℝ) *
        (Fintype.card (GS.splitL (chkSplitS n π)) : ℝ) *
        (2 : ℝ) ^ (-(∑ r ∈ chkActiveBlocks n π,
          (patA n π r + patE n π r - 2 * chkEps * ((chkBlk n r).card : ℝ)))) := fun ν => by
    have hflip : unifAvg (fun p : (Fin n → ZMod Q) ×
          (Fin (chkMaxBlockShifts n) → Fin n → ZMod Q) =>
          ((chkListA GS b p.1 p.2 π ν).card : ℝ) * ((chkListB GS b p.2 π ν).card : ℝ)) =
        unifAvg (fun θ : Fin (chkMaxBlockShifts n) → Fin n → ZMod Q =>
          unifAvg (fun φ : Fin n → ZMod Q => ((chkListA GS b φ θ π ν).card : ℝ)) *
            ((chkListB GS b θ π ν).card : ℝ)) := by
      rw [← unifAvg_equiv (Equiv.prodComm (Fin (chkMaxBlockShifts n) → Fin n → ZMod Q)
          (Fin n → ZMod Q))
        (fun p : (Fin n → ZMod Q) × (Fin (chkMaxBlockShifts n) → Fin n → ZMod Q) =>
          ((chkListA GS b p.1 p.2 π ν).card : ℝ) * ((chkListB GS b p.2 π ν).card : ℝ))]
      simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
      rw [unifAvg_prod (fun (θ : Fin (chkMaxBlockShifts n) → Fin n → ZMod Q)
        (φ : Fin n → ZMod Q) =>
        ((chkListA GS b φ θ π ν).card : ℝ) * ((chkListB GS b θ π ν).card : ℝ))]
      refine congrArg unifAvg (funext fun θ => ?_)
      have hpull : (fun φ : Fin n → ZMod Q => ((chkListA GS b φ θ π ν).card : ℝ) *
          ((chkListB GS b θ π ν).card : ℝ)) =
          fun φ => ((chkListB GS b θ π ν).card : ℝ) * ((chkListA GS b φ θ π ν).card : ℝ) :=
        funext fun _ => mul_comm _ _
      rw [hpull, unifAvg_mul_left, mul_comm]
    rw [hflip]
    set cA := (Fintype.card (GS.splitH (chkSplitS n π)) : ℝ) *
      (2 : ℝ) ^ (-(∑ r ∈ chkActiveBlocks n π, (patA n π r - chkEps * ((chkBlk n r).card : ℝ))))
    have hstep1 : unifAvg (fun θ : Fin (chkMaxBlockShifts n) → Fin n → ZMod Q =>
        unifAvg (fun φ : Fin n → ZMod Q => ((chkListA GS b φ θ π ν).card : ℝ)) *
          ((chkListB GS b θ π ν).card : ℝ)) ≤
        cA * unifAvg (fun θ : Fin (chkMaxBlockShifts n) → Fin n → ZMod Q =>
          ((chkListB GS b θ π ν).card : ℝ)) := by
      rw [← unifAvg_mul_left]
      exact unifAvg_le_of_pointwise fun θ =>
        mul_le_mul_of_nonneg_right (expected_single_listA_over_phi GS b θ π ν) (Nat.cast_nonneg _)
    refine hstep1.trans ((mul_le_mul_of_nonneg_left
      (expected_single_listB_over_theta GS b π ν) (by positivity)).trans_eq ?_)
    dsimp only [cA]
    have hpow_comb :
        (2 : ℝ) ^ (-(∑ r ∈ chkActiveBlocks n π, (patA n π r - chkEps * ((chkBlk n r).card : ℝ)))) *
        (2 : ℝ) ^ (-(∑ r ∈ chkActiveBlocks n π, (patE n π r - chkEps * ((chkBlk n r).card : ℝ)))) =
        (2 : ℝ) ^ (-(∑ r ∈ chkActiveBlocks n π,
          (patA n π r + patE n π r - 2 * chkEps * ((chkBlk n r).card : ℝ)))) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      rw [← neg_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun r _ => by ring
    calc
      (Fintype.card (GS.splitH (chkSplitS n π)) : ℝ) *
        (2 : ℝ) ^ (-(∑ r ∈ chkActiveBlocks n π, (patA n π r - chkEps * ((chkBlk n r).card : ℝ)))) *
        ((Fintype.card (GS.splitL (chkSplitS n π)) : ℝ) *
          (2 : ℝ) ^ (-(∑ r ∈ chkActiveBlocks n π, (patE n π r - chkEps * ((chkBlk n r).card : ℝ)))))
          = (Fintype.card (GS.splitH (chkSplitS n π)) : ℝ) *
            (Fintype.card (GS.splitL (chkSplitS n π)) : ℝ) *
            ((2 : ℝ) ^ (-(∑ r ∈ chkActiveBlocks n π, (patA n π r - chkEps *
              ((chkBlk n r).card : ℝ)))) *
             (2 : ℝ) ^ (-(∑ r ∈ chkActiveBlocks n π, (patE n π r - chkEps *
              ((chkBlk n r).card : ℝ))))) := by ring
      _ = _ := by rw [hpow_comb]
  calc
    ∑ ν : ChkBkt n π, _ ≤ ∑ _ν : ChkBkt n π, _ := Finset.sum_le_sum fun ν _ => hν_bd ν
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end Filtering

end Papers.subset_sum_product_0488
