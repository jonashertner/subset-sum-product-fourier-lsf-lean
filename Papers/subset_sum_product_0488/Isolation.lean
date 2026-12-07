module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Isolation Lemma (Mulmuley-Vazirani-Vazirani) for Subset Sum and Subset Product

This module proves the exact Mulmuley-Vazirani-Vazirani Isolation Lemma over
`Finset (Fin n -> Bool)` via fiber counting (`Fintype.card_pi` and coordinate splitting),
together with its instantiations for:
1. Additive Subset Sum transformed weights `c_i = C * a_i + (u_i + 1)` with `C = 1 + n * W`
   (OpenAI `[138]` Lemma 2.1).
2. Multiplicative Exact Subset Product `(prod_{i in I} a_i = t, sum_{i in I} (u_i + 1) = s)`.
-/

public section

namespace Papers.subset_sum_product_0488

open scoped BigOperators

/-- Weight of a Boolean indicator vector `x : Fin n -> Bool` under coordinate weights
`val (u i)`. -/
def boolWeight {n W : ℕ} (val : Fin W → ℕ) (u : Fin n → Fin W) (x : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, if x i then val (u i) else 0

lemma boolWeight_def {n W : ℕ} (val : Fin W → ℕ) (u : Fin n → Fin W) (x : Fin n → Bool) :
    boolWeight val u x = ∑ i : Fin n, if x i then val (u i) else 0 := by rfl

/-- Weight of `x` excluding coordinate `i`. -/
def boolWeightExcept {n W : ℕ} (val : Fin W → ℕ) (u : Fin n → Fin W) (i : Fin n)
    (x : Fin n → Bool) : ℕ :=
  ∑ j ∈ Finset.univ.erase i, if x j then val (u j) else 0

lemma boolWeight_eq_add_except {n W : ℕ} (val : Fin W → ℕ) (u : Fin n → Fin W)
    (i : Fin n) (x : Fin n → Bool) :
    boolWeight val u x =
      (if x i then val (u i) else 0) + boolWeightExcept val u i x := by
  unfold boolWeight boolWeightExcept
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]

lemma boolWeightExcept_update {n W : ℕ} (val : Fin W → ℕ) (u : Fin n → Fin W)
    (i : Fin n) (w : Fin W) (x : Fin n → Bool) :
    boolWeightExcept val (Function.update u i w) i x = boolWeightExcept val u i x := by
  unfold boolWeightExcept
  refine Finset.sum_congr rfl fun j hj => ?_
  have hji : j ≠ i := (Finset.mem_erase.mp hj).1
  simp [Function.update_of_ne hji]

/-- `u` isolates a nonempty family `F` if `F` has a unique minimum-weight member. -/
def hasUniqueMin {n W : ℕ} (val : Fin W → ℕ) (F : Finset (Fin n → Bool))
    (u : Fin n → Fin W) : Prop :=
  ∃! x, x ∈ F ∧ ∀ y ∈ F, boolWeight val u x ≤ boolWeight val u y

lemma hasUniqueMin_iff {n W : ℕ} (val : Fin W → ℕ) (F : Finset (Fin n → Bool))
    (u : Fin n → Fin W) :
    hasUniqueMin val F u ↔ ∃! x, x ∈ F ∧ ∀ y ∈ F, boolWeight val u x ≤ boolWeight val u y := by
  rfl

/-- Classical decidability instance for `hasUniqueMin`. -/
noncomputable local instance instDecidableHasUniqueMin {n W : ℕ} (val : Fin W → ℕ)
    (F : Finset (Fin n → Bool)) (u : Fin n → Fin W) :
    Decidable (hasUniqueMin val F u) :=
  Classical.propDecidable _

/-- Coordinate `i` is ambiguous for `u` on `F` if there exist minimum-weight members of `F`
taking both `true` and `false` at `i`. -/
def isBadCoord {n W : ℕ} (val : Fin W → ℕ) (F : Finset (Fin n → Bool))
    (i : Fin n) (u : Fin n → Fin W) : Prop :=
  ∃ x ∈ F, ∃ y ∈ F, x i = true ∧ y i = false ∧
    (∀ z ∈ F, boolWeight val u x ≤ boolWeight val u z) ∧
    (∀ z ∈ F, boolWeight val u y ≤ boolWeight val u z)

/-- Classical decidability instance for `isBadCoord`. -/
noncomputable local instance instDecidableIsBadCoord {n W : ℕ} (val : Fin W → ℕ)
    (F : Finset (Fin n → Bool)) (i : Fin n) (u : Fin n → Fin W) :
    Decidable (isBadCoord val F i u) :=
  Classical.propDecidable _

lemma not_hasUniqueMin_imp_exists_badCoord {n W : ℕ} (val : Fin W → ℕ)
    {F : Finset (Fin n → Bool)} (hF : F.Nonempty) (u : Fin n → Fin W)
    (hnot : ¬ hasUniqueMin val F u) :
    ∃ i : Fin n, isBadCoord val F i u := by
  obtain ⟨x, hxF, hxMin⟩ := F.exists_min_image (boolWeight val u) hF
  have hne : ∃ y, (y ∈ F ∧ ∀ z ∈ F, boolWeight val u y ≤ boolWeight val u z) ∧ y ≠ x := by
    by_contra hall
    push Not at hall
    exact hnot ⟨x, ⟨hxF, hxMin⟩, fun y hy => hall y hy⟩
  obtain ⟨y, ⟨hyF, hyMin⟩, hyx⟩ := hne
  have hdiff : ∃ i : Fin n, x i ≠ y i := by
    by_contra hsame
    push Not at hsame
    exact hyx (funext fun i => (hsame i).symm)
  obtain ⟨i, hi⟩ := hdiff
  cases hxi : x i <;> cases hyi : y i
  · exact absurd (hxi.trans hyi.symm) hi
  · exact ⟨i, y, hyF, x, hxF, hyi, hxi, hyMin, hxMin⟩
  · exact ⟨i, x, hxF, y, hyF, hxi, hyi, hxMin, hyMin⟩
  · exact absurd (hxi.trans hyi.symm) hi

/-- Fiber uniqueness: fixing all coordinates of `u` except `i`, at most one value `w : Fin W`
at coordinate `i` can satisfy `isBadCoord val F i (Function.update u i w)`. -/
lemma isBadCoord_unique_fiber {n W : ℕ} {val : Fin W → ℕ} (hval : Function.Injective val)
    (F : Finset (Fin n → Bool)) (i : Fin n) (u : Fin n → Fin W) {w₁ w₂ : Fin W}
    (h1 : isBadCoord val F i (Function.update u i w₁))
    (h2 : isBadCoord val F i (Function.update u i w₂)) :
    w₁ = w₂ := by
  obtain ⟨x₁, hx₁F, y₁, hy₁F, hx₁i, hy₁i, hx₁Min, hy₁Min⟩ := h1
  obtain ⟨x₂, hx₂F, y₂, hy₂F, hx₂i, hy₂i, hx₂Min, hy₂Min⟩ := h2
  have eq_true_1 : boolWeight val (Function.update u i w₁) x₁ =
      val w₁ + boolWeightExcept val u i x₁ := by
    rw [boolWeight_eq_add_except, hx₁i]
    simp [boolWeightExcept_update]
  have eq_true_2 : boolWeight val (Function.update u i w₂) x₂ =
      val w₂ + boolWeightExcept val u i x₂ := by
    rw [boolWeight_eq_add_except, hx₂i]
    simp [boolWeightExcept_update]
  have eq_false_1 : boolWeight val (Function.update u i w₁) y₁ =
      boolWeightExcept val u i y₁ := by
    rw [boolWeight_eq_add_except, hy₁i]
    simp [boolWeightExcept_update]
  have eq_false_2 : boolWeight val (Function.update u i w₂) y₂ =
      boolWeightExcept val u i y₂ := by
    rw [boolWeight_eq_add_except, hy₂i]
    simp [boolWeightExcept_update]
  -- Compare `x₁` and `x₂` on the `i = true` slice:
  have h12_true : boolWeightExcept val u i x₁ ≤ boolWeightExcept val u i x₂ := by
    have h := hx₁Min x₂ hx₂F
    rw [eq_true_1, boolWeight_eq_add_except val _ i x₂, hx₂i] at h
    simp [boolWeightExcept_update] at h
    omega
  have h21_true : boolWeightExcept val u i x₂ ≤ boolWeightExcept val u i x₁ := by
    have h := hx₂Min x₁ hx₁F
    rw [eq_true_2, boolWeight_eq_add_except val _ i x₁, hx₁i] at h
    simp [boolWeightExcept_update] at h
    omega
  have hA : boolWeightExcept val u i x₁ = boolWeightExcept val u i x₂ :=
    le_antisymm h12_true h21_true
  -- Compare `y₁` and `y₂` on the `i = false` slice:
  have h12_false : boolWeightExcept val u i y₁ ≤ boolWeightExcept val u i y₂ := by
    have h := hy₁Min y₂ hy₂F
    rw [eq_false_1, boolWeight_eq_add_except val _ i y₂, hy₂i] at h
    simpa [boolWeightExcept_update] using h
  have h21_false : boolWeightExcept val u i y₂ ≤ boolWeightExcept val u i y₁ := by
    have h := hy₂Min y₁ hy₁F
    rw [eq_false_2, boolWeight_eq_add_except val _ i y₁, hy₁i] at h
    simpa [boolWeightExcept_update] using h
  have hB : boolWeightExcept val u i y₁ = boolWeightExcept val u i y₂ :=
    le_antisymm h12_false h21_false
  -- Both `x₁, y₁` achieve the minimum under `w₁`, and `x₂, y₂` under `w₂`:
  have heq1 : val w₁ + boolWeightExcept val u i x₁ = boolWeightExcept val u i y₁ := by
    have hle1 : boolWeight val (Function.update u i w₁) x₁ ≤
        boolWeight val (Function.update u i w₁) y₁ := hx₁Min y₁ hy₁F
    have hle2 : boolWeight val (Function.update u i w₁) y₁ ≤
        boolWeight val (Function.update u i w₁) x₁ := hy₁Min x₁ hx₁F
    rw [eq_true_1, eq_false_1] at hle1 hle2
    omega
  have heq2 : val w₂ + boolWeightExcept val u i x₂ = boolWeightExcept val u i y₂ := by
    have hle1 : boolWeight val (Function.update u i w₂) x₂ ≤
        boolWeight val (Function.update u i w₂) y₂ := hx₂Min y₂ hy₂F
    have hle2 : boolWeight val (Function.update u i w₂) y₂ ≤
        boolWeight val (Function.update u i w₂) x₂ := hy₂Min x₂ hx₂F
    rw [eq_true_2, eq_false_2] at hle1 hle2
    omega
  apply hval
  omega

/-- For each coordinate `i : Fin n`, the bad set `{u | isBadCoord val F i u}` injects into
`{j : Fin n // j ≠ i} -> Fin W`, hence has cardinality at most `W ^ (n - 1)`. -/
theorem card_badCoord_le {n W : ℕ} {val : Fin W → ℕ} (hval : Function.Injective val)
    (F : Finset (Fin n → Bool)) (i : Fin n) :
    (Finset.univ.filter (isBadCoord val F i)).card ≤ W ^ (n - 1) := by
  let proj : (Fin n → Fin W) → ({j : Fin n // j ≠ i} → Fin W) :=
    fun u j => u j.1
  have hinj : Set.InjOn proj (Finset.univ.filter (isBadCoord val F i)) := by
    intro u₁ hu₁ u₂ hu₂ hproj
    have hb₁ : isBadCoord val F i u₁ := (Finset.mem_filter.mp hu₁).2
    have hb₂ : isBadCoord val F i u₂ := (Finset.mem_filter.mp hu₂).2
    have hne : ∀ j : Fin n, j ≠ i → u₁ j = u₂ j := fun j hj =>
      congr_fun hproj ⟨j, hj⟩
    have hupd₁ : Function.update u₁ i (u₁ i) = u₁ := Function.update_eq_self i u₁
    have hupd₂ : Function.update u₁ i (u₂ i) = u₂ := by
      ext j
      by_cases hji : j = i
      · subst hji; simp
      · simp [Function.update_of_ne hji, hne j hji]
    have hi_eq : u₁ i = u₂ i :=
      isBadCoord_unique_fiber hval F i u₁ (hupd₁.symm ▸ hb₁) (hupd₂.symm ▸ hb₂)
    funext j
    by_cases hji : j = i
    · subst hji; exact hi_eq
    · exact hne j hji
  have hcard_sub : Fintype.card {j : Fin n // j ≠ i} = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    have h1 : Fintype.card {j : Fin n // j = i} = 1 := Fintype.card_unique
    omega
  calc
    (Finset.univ.filter (isBadCoord val F i)).card
        = ((Finset.univ.filter (isBadCoord val F i)).image proj).card :=
          (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset ({j : Fin n // j ≠ i} → Fin W)).card :=
          Finset.card_le_card (Finset.subset_univ _)
    _ = Fintype.card ({j : Fin n // j ≠ i} → Fin W) := Finset.card_univ
    _ = W ^ Fintype.card {j : Fin n // j ≠ i} := by
          rw [Fintype.card_fun, Fintype.card_fin]
    _ = W ^ (n - 1) := by rw [hcard_sub]

/-- Exact counting form of the Mulmuley-Vazirani-Vazirani Isolation Lemma. -/
theorem mvv_isolation_card {n W : ℕ} {val : Fin W → ℕ} (hval : Function.Injective val)
    {F : Finset (Fin n → Bool)} (hF : F.Nonempty) :
    W ^ n ≤ (Finset.univ.filter (hasUniqueMin val F)).card + n * W ^ (n - 1) := by
  have htot : (Finset.univ : Finset (Fin n → Fin W)).card = W ^ n := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n → Fin W)))
    (p := hasUniqueMin val F)
  rw [htot] at hsplit
  have hbad : (Finset.univ.filter (fun u => ¬ hasUniqueMin val F u)).card ≤ n * W ^ (n - 1) := by
    have hsub : Finset.univ.filter (fun u => ¬ hasUniqueMin val F u) ⊆
        Finset.univ.biUnion (fun i : Fin n => Finset.univ.filter (isBadCoord val F i)) := by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      obtain ⟨i, hi⟩ := not_hasUniqueMin_imp_exists_badCoord val hF u hu
      exact Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hi⟩⟩
    calc
      (Finset.univ.filter (fun u => ¬ hasUniqueMin val F u)).card
          ≤ (Finset.univ.biUnion (fun i : Fin n => Finset.univ.filter (isBadCoord val F i))).card :=
            Finset.card_le_card hsub
      _ ≤ ∑ i : Fin n, (Finset.univ.filter (isBadCoord val F i)).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin n, W ^ (n - 1) := Finset.sum_le_sum fun i _ => card_badCoord_le hval F i
      _ = n * W ^ (n - 1) := by simp
  omega

/-- Exact probability form of the Mulmuley-Vazirani-Vazirani Isolation Lemma:
for any nonempty `F : Finset (Fin n -> Bool)` and uniform weights in `Fin W` (`W > 0`),
the probability of a unique minimum-weight member is at least `1 - n / W`. -/
theorem mvv_isolation_prob {n W : ℕ} (hW : 0 < W) {val : Fin W → ℕ}
    (hval : Function.Injective val) {F : Finset (Fin n → Bool)} (hF : F.Nonempty) :
    1 - (n : ℝ) / (W : ℝ) ≤
      ((Finset.univ.filter (hasUniqueMin val F)).card : ℝ) / (W : ℝ) ^ n := by
  have hW_pos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW
  have hWn_pos : (0 : ℝ) < (W : ℝ) ^ n := pow_pos hW_pos n
  rw [le_div_iff₀ hWn_pos]
  cases n with
  | zero =>
    have hcard := mvv_isolation_card hval hF
    simp only [Nat.zero_mul, add_zero, pow_zero] at hcard
    have hcardR : (1 : ℝ) ≤ ((Finset.univ.filter (hasUniqueMin val F)).card : ℝ) := by
      exact_mod_cast hcard
    simpa using hcardR
  | succ m =>
    have hcard := mvv_isolation_card hval hF
    simp only [Nat.add_sub_cancel] at hcard
    have hcardR : ((W ^ (m + 1) : ℕ) : ℝ) ≤
        ((Finset.univ.filter (hasUniqueMin val F)).card : ℝ) +
          ((m + 1 : ℕ) : ℝ) * ((W ^ m : ℕ) : ℝ) := by
      exact_mod_cast hcard
    push_cast at hcardR
    have hpow : (W : ℝ) ^ (m + 1) = (W : ℝ) * (W : ℝ) ^ m := by ring
    have hterm : ((m + 1 : ℕ) : ℝ) / (W : ℝ) * (W : ℝ) ^ (m + 1) =
        ((m + 1 : ℕ) : ℝ) * (W : ℝ) ^ m := by
      rw [hpow]
      field_simp [hW_pos.ne']
    push_cast at hterm ⊢
    nlinarith [hterm, hcardR]

/-- At `W = 2 * n` (`n >= 1`), the isolation probability is at least `1 / 2` (and hence
at least `1 / (2 * n)`). -/
theorem mvv_isolation_prob_two_n {n : ℕ} (hn : 1 ≤ n) {val : Fin (2 * n) → ℕ}
    (hval : Function.Injective val) {F : Finset (Fin n → Bool)} (hF : F.Nonempty) :
    1 / (2 * (n : ℝ)) ≤
      ((Finset.univ.filter (hasUniqueMin val F)).card : ℝ) / ((2 * n : ℕ) : ℝ) ^ n ∧
    (1 : ℝ) / 2 ≤
      ((Finset.univ.filter (hasUniqueMin val F)).card : ℝ) / ((2 * n : ℕ) : ℝ) ^ n := by
  have hW : 0 < 2 * n := by omega
  have hprob := mvv_isolation_prob hW hval hF
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h12 : 1 - (n : ℝ) / ((2 * n : ℕ) : ℝ) = (1 : ℝ) / 2 := by
    push_cast
    field_simp [hn_pos.ne']
    ring
  rw [h12] at hprob
  have hinv : 1 / (2 * (n : ℝ)) ≤ (1 : ℝ) / 2 := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  exact ⟨hinv.trans hprob, hprob⟩

/-- OpenAI `[138]` Lemma 2.1 probability bound: for `12 * n <= W` (`W > 0`), the isolation
probability is at least `11 / 12`. -/
theorem mvv_isolation_prob_twelve_n {n W : ℕ} (hW : 0 < W) (h12 : 12 * n ≤ W)
    {val : Fin W → ℕ} (hval : Function.Injective val) {F : Finset (Fin n → Bool)}
    (hF : F.Nonempty) :
    (11 : ℝ) / 12 ≤
      ((Finset.univ.filter (hasUniqueMin val F)).card : ℝ) / (W : ℝ) ^ n := by
  have hprob := mvv_isolation_prob hW hval hF
  have hW_pos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW
  have h12R : 12 * (n : ℝ) ≤ (W : ℝ) := by exact_mod_cast h12
  have hfrac : (n : ℝ) / (W : ℝ) ≤ 1 / 12 := by
    rw [div_le_div_iff₀ hW_pos (by norm_num)]
    linarith
  linarith

/-! ### Bridge to `Finset (Fin n)`, Transformed Weights, and Subset Sum / Subset Product -/

/-- Equivalence between `Fin n -> Bool` and `Finset (Fin n)`. -/
def boolEquivFinset (n : ℕ) : (Fin n → Bool) ≃ Finset (Fin n) where
  toFun x := Finset.univ.filter (fun i => x i = true)
  invFun I := fun i => decide (i ∈ I)
  left_inv x := by
    ext i
    simp
  right_inv I := by
    ext i
    simp

/-- Positive tie weight `valPos w = w.val + 1` in `{1, ..., W}`. -/
def valPos {W : ℕ} (w : Fin W) : ℕ := w.val + 1

lemma valPos_def {W : ℕ} (w : Fin W) : valPos w = w.val + 1 := by rfl

lemma valPos_injective {W : ℕ} : Function.Injective (@valPos W) := by
  intro a b h
  unfold valPos at h
  exact Fin.ext (by omega)

lemma boolWeight_valPos_eq_sum {n W : ℕ} (u : Fin n → Fin W) (x : Fin n → Bool) :
    boolWeight valPos u x = ∑ i ∈ boolEquivFinset n x, valPos (u i) := by
  unfold boolWeight boolEquivFinset
  simp [Finset.sum_filter]

/-- Transformed Subset Sum weights `c_i = C * a_i + (u_i + 1)` with `C = 1 + n * W`. -/
def transformedWeight {n W : ℕ} (a : Fin n → ℕ) (u : Fin n → Fin W) (i : Fin n) : ℕ :=
  (1 + n * W) * a i + valPos (u i)

lemma transformedWeight_def {n W : ℕ} (a : Fin n → ℕ) (u : Fin n → Fin W) (i : Fin n) :
    transformedWeight a u i = (1 + n * W) * a i + valPos (u i) := by rfl

lemma sum_valPos_le {n W : ℕ} (u : Fin n → Fin W) (I : Finset (Fin n)) :
    ∑ i ∈ I, valPos (u i) ≤ n * W := by
  calc
    ∑ i ∈ I, valPos (u i) ≤ ∑ _i ∈ I, W :=
      Finset.sum_le_sum fun i _ => Nat.succ_le_of_lt (u i).isLt
    _ = I.card * W := by simp
    _ ≤ n * W := Nat.mul_le_mul_right W (by simpa using I.card_le_univ)

/-- OpenAI `[138]` Lemma 2.1 equivalence: a subset `I` has transformed sum `(1 + n*W)*t + s`
(for `s <= n * W`) if and only if `sum_{i in I} a_i = t` and `sum_{i in I} (u_i + 1) = s`. -/
theorem transformedWeight_sum_iff {n W : ℕ} (a : Fin n → ℕ) (u : Fin n → Fin W)
    (t s : ℕ) (hs : s ≤ n * W) (I : Finset (Fin n)) :
    ∑ i ∈ I, transformedWeight a u i = (1 + n * W) * t + s ↔
      (∑ i ∈ I, a i = t) ∧ (∑ i ∈ I, valPos (u i) = s) := by
  have hdecomp : ∑ i ∈ I, transformedWeight a u i =
      (1 + n * W) * (∑ i ∈ I, a i) + ∑ i ∈ I, valPos (u i) := by
    unfold transformedWeight
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hdecomp]
  constructor
  · intro heq
    have hu : ∑ i ∈ I, valPos (u i) < 1 + n * W := by
      have := sum_valPos_le u I; omega
    have hs' : s < 1 + n * W := by omega
    have hmod := congrArg (· % (1 + n * W)) heq
    simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hs'] at hmod
    have hdiv := congrArg (· / (1 + n * W)) heq
    have hpos : 0 < 1 + n * W := by omega
    rw [Nat.mul_add_div hpos, Nat.mul_add_div hpos,
      Nat.div_eq_of_lt hu, Nat.div_eq_of_lt hs', add_zero, add_zero] at hdiv
    exact ⟨hdiv, hmod⟩
  · rintro ⟨ha, hu⟩
    rw [ha, hu]

/-- Exact YES/NO equivalence between original Subset Sum and transformed targets
`t_s = (1 + n*W)*t + s`, `0 <= s <= n * W`. -/
theorem subsetSum_iff_transformed {n W : ℕ} (a : Fin n → ℕ) (u : Fin n → Fin W) (t : ℕ) :
    (∃ I : Finset (Fin n), ∑ i ∈ I, a i = t) ↔
      ∃ s ≤ n * W, ∃ I : Finset (Fin n),
        ∑ i ∈ I, transformedWeight a u i = (1 + n * W) * t + s := by
  constructor
  · rintro ⟨I, hI⟩
    exact ⟨∑ i ∈ I, valPos (u i), sum_valPos_le u I, I,
      (transformedWeight_sum_iff a u t _ (sum_valPos_le u I) I).mpr ⟨hI, rfl⟩⟩
  · rintro ⟨s, hs, I, hI⟩
    exact ⟨I, ((transformedWeight_sum_iff a u t s hs I).mp hI).1⟩

/-- If `u` isolates the Subset Sum solution family `F_add`, then some `s <= n * W` has a
unique transformed solution `I` with `sum_{i in I} c_i = (1 + n * W) * t + s`. -/
theorem subsetSum_isolated_target {n W : ℕ} (a : Fin n → ℕ) (u : Fin n → Fin W) (t : ℕ)
    (hiso : hasUniqueMin valPos
      (Finset.univ.filter fun x : Fin n → Bool => ∑ i ∈ boolEquivFinset n x, a i = t) u) :
    ∃ s ≤ n * W, ∃! I : Finset (Fin n),
      ∑ i ∈ I, transformedWeight a u i = (1 + n * W) * t + s := by
  obtain ⟨x, ⟨hxF, hxMin⟩, hxUniq⟩ := hiso
  have hxa : ∑ i ∈ boolEquivFinset n x, a i = t := (Finset.mem_filter.mp hxF).2
  let I₀ := boolEquivFinset n x
  let s := ∑ i ∈ I₀, valPos (u i)
  refine ⟨s, sum_valPos_le u I₀, I₀, ?_, ?_⟩
  · exact (transformedWeight_sum_iff a u t s (sum_valPos_le u I₀) I₀).mpr ⟨hxa, rfl⟩
  · intro J hJ
    obtain ⟨hJa, hJu⟩ := (transformedWeight_sum_iff a u t s (sum_valPos_le u I₀) J).mp hJ
    let y := (boolEquivFinset n).symm J
    have hyJ : boolEquivFinset n y = J := (boolEquivFinset n).apply_symm_apply J
    have hyF : y ∈ Finset.univ.filter (fun z : Fin n → Bool =>
        ∑ i ∈ boolEquivFinset n z, a i = t) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ y, by rw [hyJ]; exact hJa⟩
    have hyMin : ∀ z ∈ Finset.univ.filter (fun z : Fin n → Bool =>
        ∑ i ∈ boolEquivFinset n z, a i = t), boolWeight valPos u y ≤ boolWeight valPos u z := by
      intro z hz
      have hwy : boolWeight valPos u y = boolWeight valPos u x := by
        rw [boolWeight_valPos_eq_sum, boolWeight_valPos_eq_sum, hyJ, hJu]
      rw [hwy]
      exact hxMin z hz
    have hyx : y = x := hxUniq y ⟨hyF, hyMin⟩
    rw [← hyJ, hyx]

/-- If `u` isolates the Subset Product solution family `F_mul`, then some `s <= n * W` has a
unique subset `I` with `prod_{i in I} a_i = t` and `sum_{i in I} (u_i + 1) = s`. -/
theorem subsetProduct_isolated_target {n W : ℕ} (a : Fin n → ℕ) (u : Fin n → Fin W) (t : ℕ)
    (hiso : hasUniqueMin valPos
      (Finset.univ.filter fun x : Fin n → Bool => ∏ i ∈ boolEquivFinset n x, a i = t) u) :
    ∃ s ≤ n * W, ∃! I : Finset (Fin n),
      (∏ i ∈ I, a i = t) ∧ (∑ i ∈ I, valPos (u i) = s) := by
  obtain ⟨x, ⟨hxF, hxMin⟩, hxUniq⟩ := hiso
  have hxa : ∏ i ∈ boolEquivFinset n x, a i = t := (Finset.mem_filter.mp hxF).2
  let I₀ := boolEquivFinset n x
  let s := ∑ i ∈ I₀, valPos (u i)
  refine ⟨s, sum_valPos_le u I₀, I₀, ⟨hxa, rfl⟩, ?_⟩
  · intro J ⟨hJa, hJu⟩
    let y := (boolEquivFinset n).symm J
    have hyJ : boolEquivFinset n y = J := (boolEquivFinset n).apply_symm_apply J
    have hyF : y ∈ Finset.univ.filter (fun z : Fin n → Bool =>
        ∏ i ∈ boolEquivFinset n z, a i = t) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ y, by rw [hyJ]; exact hJa⟩
    have hyMin : ∀ z ∈ Finset.univ.filter (fun z : Fin n → Bool =>
        ∏ i ∈ boolEquivFinset n z, a i = t), boolWeight valPos u y ≤ boolWeight valPos u z := by
      intro z hz
      have hwy : boolWeight valPos u y = boolWeight valPos u x := by
        rw [boolWeight_valPos_eq_sum, boolWeight_valPos_eq_sum, hyJ, hJu]
      rw [hwy]
      exact hxMin z hz
    have hyx : y = x := hxUniq y ⟨hyF, hyMin⟩
    rw [← hyJ, hyx]

end Papers.subset_sum_product_0488
