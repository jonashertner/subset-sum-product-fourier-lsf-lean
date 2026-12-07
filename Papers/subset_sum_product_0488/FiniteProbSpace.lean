module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Papers.subset_sum_product_0488.AliasExtraction
public import Papers.subset_sum_product_0488.PrimeCollisions

import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform Finite Probability Spaces, Exact Quotient Pushforwards & Concrete BSGS Discrete Logs

Provides the foundational finite-probability-space machinery and concrete Baby-Step Giant-Step
discrete-log implementation used by the end-to-end randomized Subset Sum and Exact Subset Product
algorithms:
1. Exact uniform counting probability `unifProb` and expectation `unifAvg` over arbitrary finite
   product spaces `Ω` (union bounds, Markov inequality, Fubini product marginalization,
   independent `T`-trial failure amplification).
2. Exact uniform pushforwards along modular reductions `Fin M → Fin m`, `ZMod M → ZMod m`,
   `(ι → ZMod M) → (ι → ZMod m)`, and `Fin M → (ZMod P)ˣ` whenever `m ∣ M` (allowing all
   dependent-modulus random variables to live on a single non-dependent Cartesian product space
   with zero weighting skew).
3. Elementary telescoping lower bound `φ(m) / m ≥ 1 / B` for `2 ≤ m < 2^B`, concrete randomized
   primitive-root finder `findPrimRoot`, and concrete sound-and-complete Baby-Step Giant-Step
   discrete-log routine `bsgsDlog` (`bsgsDlog_spec`, zero integer factoring of inputs `a_i` or `t`).
-/

public section

namespace Papers.subset_sum_product_0488

open scoped BigOperators

/-! ### Part 1: Uniform Counting Probability & Expectation on Finite Spaces -/

/-- Exact uniform expectation of `f : Ω → ℝ` over a finite type `Ω`. -/
noncomputable def unifAvg {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) : ℝ :=
  (∑ ω : Ω, f ω) / (Fintype.card Ω : ℝ)

lemma unifAvg_def {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) :
    unifAvg f = (∑ ω : Ω, f ω) / (Fintype.card Ω : ℝ) := by rfl

/-- Exact uniform counting probability of an event `E : Ω → Prop` over a finite type `Ω`. -/
noncomputable def unifProb {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : ℝ :=
  letI := Classical.decPred E
  ((Finset.univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ)

lemma unifProb_eq_card_div {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    unifProb E = ((Finset.univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold unifProb
  congr 1
  exact congrArg (fun s : Finset Ω => (s.card : ℝ)) (Finset.filter_congr_decidable _ _ _)

lemma unifProb_eq_unifAvg {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    unifProb E = unifAvg (fun ω : Ω => if E ω then (1 : ℝ) else 0) := by
  rw [unifProb_eq_card_div E, unifAvg]
  congr 1
  simp [Finset.sum_boole]

lemma unifProb_nonneg {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : 0 ≤ unifProb E := by
  classical
  rw [unifProb_eq_card_div E]
  positivity

lemma unifProb_le_one {Ω : Type*} [Fintype Ω] [Nonempty Ω] (E : Ω → Prop) :
    unifProb E ≤ 1 := by
  classical
  rw [unifProb_eq_card_div E]
  have hpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_one hpos]
  exact_mod_cast (Finset.card_le_univ (Finset.univ.filter E))

lemma unifProb_compl {Ω : Type*} [Fintype Ω] [Nonempty Ω] (E : Ω → Prop) :
    unifProb (fun ω => ¬ E ω) = 1 - unifProb E := by
  classical
  rw [unifProb_eq_card_div E, unifProb_eq_card_div (fun ω => ¬ E ω)]
  have hpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : (Finset.univ.filter E).card + (Finset.univ.filter (fun ω => ¬ E ω)).card =
      Fintype.card Ω := by
    simpa using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Ω)) (p := E)
  have hR : ((Finset.univ.filter E).card : ℝ) +
      ((Finset.univ.filter (fun ω => ¬ E ω)).card : ℝ) = (Fintype.card Ω : ℝ) := by
    exact_mod_cast hsum
  have hdiv : ((Finset.univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ) +
      ((Finset.univ.filter (fun ω => ¬ E ω)).card : ℝ) / (Fintype.card Ω : ℝ) = 1 := by
    rw [← add_div, hR, div_self hpos.ne']
  linarith

lemma unifProb_mono {Ω : Type*} [Fintype Ω] {E₁ E₂ : Ω → Prop}
    (h : ∀ ω, E₁ ω → E₂ ω) : unifProb E₁ ≤ unifProb E₂ := by
  classical
  rw [unifProb_eq_card_div E₁, unifProb_eq_card_div E₂]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card (fun ω hω =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ω (Finset.mem_filter.mp hω).2⟩)

lemma unifProb_congr {Ω : Type*} [Fintype Ω] {E₁ E₂ : Ω → Prop}
    (h : ∀ ω, E₁ ω ↔ E₂ ω) : unifProb E₁ = unifProb E₂ :=
  le_antisymm (unifProb_mono fun ω h1 => (h ω).mp h1) (unifProb_mono fun ω h2 => (h ω).mpr h2)

lemma unifProb_false {Ω : Type*} [Fintype Ω] : unifProb (fun _ : Ω => False) = 0 := by
  classical
  rw [unifProb_eq_card_div]
  simp

lemma unifProb_true {Ω : Type*} [Fintype Ω] [Nonempty Ω] : unifProb (fun _ : Ω => True) = 1 := by
  classical
  rw [unifProb_eq_card_div]
  have hpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  simp [hpos.ne']

lemma unifProb_or_le {Ω : Type*} [Fintype Ω] (E₁ E₂ : Ω → Prop) :
    unifProb (fun ω => E₁ ω ∨ E₂ ω) ≤ unifProb E₁ + unifProb E₂ := by
  classical
  rw [unifProb_eq_card_div (fun ω => E₁ ω ∨ E₂ ω),
    unifProb_eq_card_div E₁, unifProb_eq_card_div E₂, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hsub : Finset.univ.filter (fun ω : Ω => E₁ ω ∨ E₂ ω) ⊆
      Finset.univ.filter E₁ ∪ Finset.univ.filter E₂ := by
    intro ω hω
    rcases (Finset.mem_filter.mp hω).2 with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
  have hle : (Finset.univ.filter (fun ω : Ω => E₁ ω ∨ E₂ ω)).card ≤
      (Finset.univ.filter E₁).card + (Finset.univ.filter E₂).card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  exact_mod_cast hle

lemma unifProb_exists_mem_le {Ω ι : Type*} [Fintype Ω] (s : Finset ι) (E : ι → Ω → Prop) :
    unifProb (fun ω => ∃ i ∈ s, E i ω) ≤ ∑ i ∈ s, unifProb (E i) := by
  classical
  rw [unifProb_eq_card_div (fun ω => ∃ i ∈ s, E i ω)]
  simp_rw [unifProb_eq_card_div (E _)]
  rw [← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hsub : Finset.univ.filter (fun ω : Ω => ∃ i ∈ s, E i ω) ⊆
      s.biUnion (fun i => Finset.univ.filter (E i)) := by
    intro ω hω
    rcases (Finset.mem_filter.mp hω).2 with ⟨i, hi, hE⟩
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE⟩⟩
  have hle : (Finset.univ.filter (fun ω : Ω => ∃ i ∈ s, E i ω)).card ≤
      ∑ i ∈ s, (Finset.univ.filter (E i)).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  exact_mod_cast hle

lemma unifProb_exists_le {Ω ι : Type*} [Fintype Ω] [Fintype ι] (E : ι → Ω → Prop) :
    unifProb (fun ω => ∃ i : ι, E i ω) ≤ ∑ i : ι, unifProb (E i) := by
  have heq : (fun ω : Ω => ∃ i : ι, E i ω) = (fun ω => ∃ i ∈ (Finset.univ : Finset ι), E i ω) := by
    ext ω; simp
  rw [heq]
  exact unifProb_exists_mem_le Finset.univ E

lemma unifAvg_nonneg {Ω : Type*} [Fintype Ω] {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) :
    0 ≤ unifAvg f :=
  div_nonneg (Finset.sum_nonneg fun ω _ => hf ω) (Nat.cast_nonneg _)

lemma unifAvg_le_of_pointwise {Ω : Type*} [Fintype Ω] {f g : Ω → ℝ}
    (h : ∀ ω, f ω ≤ g ω) : unifAvg f ≤ unifAvg g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => h ω) (Nat.cast_nonneg _)

lemma unifAvg_const {Ω : Type*} [Fintype Ω] [Nonempty Ω] (c : ℝ) :
    unifAvg (fun _ : Ω => c) = c := by
  unfold unifAvg
  have hpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  simp [Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hpos.ne']

lemma unifAvg_add {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ) :
    unifAvg (fun ω => f ω + g ω) = unifAvg f + unifAvg g := by
  unfold unifAvg
  rw [Finset.sum_add_distrib, add_div]

lemma unifAvg_sum {Ω ι : Type*} [Fintype Ω] (s : Finset ι) (f : ι → Ω → ℝ) :
    unifAvg (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, unifAvg (f i) := by
  unfold unifAvg
  rw [Finset.sum_comm, Finset.sum_div]

lemma unifAvg_mul_left {Ω : Type*} [Fintype Ω] (c : ℝ) (f : Ω → ℝ) :
    unifAvg (fun ω => c * f ω) = c * unifAvg f := by
  unfold unifAvg
  rw [← Finset.mul_sum, mul_div_assoc]

/-- Markov's inequality on a finite uniform probability space. -/
theorem unifProb_markov {Ω : Type*} [Fintype Ω] {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω)
    {t : ℝ} (ht : 0 < t) :
    unifProb (fun ω => t ≤ f ω) ≤ unifAvg f / t := by
  classical
  rw [unifProb_eq_card_div (fun ω => t ≤ f ω)]
  unfold unifAvg
  rw [le_div_iff₀ ht, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  calc
    ((Finset.univ.filter (fun ω : Ω => t ≤ f ω)).card : ℝ) * t
        = ∑ _ω ∈ Finset.univ.filter (fun ω : Ω => t ≤ f ω), t := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ ω ∈ Finset.univ.filter (fun ω : Ω => t ≤ f ω), f ω :=
          Finset.sum_le_sum fun ω hω => (Finset.mem_filter.mp hω).2
    _ ≤ ∑ ω : Ω, f ω := Finset.sum_le_univ_sum_of_nonneg hf

/-! ### Part 2: Product Spaces, Fubini Marginalization & Independent Trials -/

lemma unifAvg_prod {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂] (f : Ω₁ → Ω₂ → ℝ) :
    unifAvg (fun p : Ω₁ × Ω₂ => f p.1 p.2) = unifAvg (fun ω₁ => unifAvg (fun ω₂ => f ω₁ ω₂)) := by
  unfold unifAvg
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div, div_div, mul_comm]

lemma unifProb_prod {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂] (E : Ω₁ → Ω₂ → Prop) :
    unifProb (fun p : Ω₁ × Ω₂ => E p.1 p.2) =
      unifAvg (fun ω₁ => unifProb (fun ω₂ => E ω₁ ω₂)) := by
  classical
  rw [unifProb_eq_unifAvg (fun p : Ω₁ × Ω₂ => E p.1 p.2)]
  rw [unifAvg_prod (fun ω₁ ω₂ => if E ω₁ ω₂ then (1 : ℝ) else 0)]
  refine congrArg unifAvg (funext fun ω₁ => ?_)
  exact (unifProb_eq_unifAvg (fun ω₂ => E ω₁ ω₂)).symm

lemma unifProb_prod_fst {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂] [Nonempty Ω₂]
    (E : Ω₁ → Prop) :
    unifProb (fun p : Ω₁ × Ω₂ => E p.1) = unifProb E := by
  classical
  rw [unifProb_prod (fun ω₁ (_ : Ω₂) => E ω₁)]
  have hconst : ∀ ω₁ : Ω₁, unifProb (fun _ : Ω₂ => E ω₁) = if E ω₁ then (1 : ℝ) else 0 := by
    intro ω₁
    by_cases h : E ω₁
    · simp only [h, ↓reduceIte]
      exact unifProb_true (Ω := Ω₂)
    · simp only [h, ↓reduceIte]
      exact unifProb_false (Ω := Ω₂)
  simp_rw [hconst]
  exact (unifProb_eq_unifAvg E).symm

lemma unifProb_prod_snd {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂] [Nonempty Ω₁]
    (E : Ω₂ → Prop) :
    unifProb (fun p : Ω₁ × Ω₂ => E p.2) = unifProb E := by
  rw [unifProb_prod (fun (_ : Ω₁) ω₂ => E ω₂), unifAvg_const]

/-- Conditioning rule on a product space `Ω₁ × Ω₂`: if every `ω₁` satisfying `Good₁` has
conditional failure probability `≤ δ` over `Ω₂`, then `Pr[¬ Good₁ ∨ Bad] ≤ Pr[¬ Good₁] + δ`. -/
theorem unifProb_prod_cond {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂] [Nonempty Ω₁] [Nonempty Ω₂]
    (Good₁ : Ω₁ → Prop) (Bad : Ω₁ → Ω₂ → Prop) {δ : ℝ} (hδ : 0 ≤ δ)
    (hcond : ∀ ω₁, Good₁ ω₁ → unifProb (fun ω₂ => Bad ω₁ ω₂) ≤ δ) :
    unifProb (fun p : Ω₁ × Ω₂ => ¬ Good₁ p.1 ∨ Bad p.1 p.2) ≤
      unifProb (fun ω₁ => ¬ Good₁ ω₁) + δ := by
  have h1 : unifProb (fun p : Ω₁ × Ω₂ => ¬ Good₁ p.1 ∨ Bad p.1 p.2) ≤
      unifProb (fun p : Ω₁ × Ω₂ => ¬ Good₁ p.1) +
      unifProb (fun p : Ω₁ × Ω₂ => Good₁ p.1 ∧ Bad p.1 p.2) := by
    refine (unifProb_mono fun p hp => ?_).trans (unifProb_or_le _ _)
    by_cases hg : Good₁ p.1
    · exact Or.inr ⟨hg, hp.resolve_left (not_not.mpr hg)⟩
    · exact Or.inl hg
  rw [unifProb_prod_fst (fun ω₁ => ¬ Good₁ ω₁)] at h1
  have h2 : unifProb (fun p : Ω₁ × Ω₂ => Good₁ p.1 ∧ Bad p.1 p.2) ≤ δ := by
    rw [unifProb_prod (fun ω₁ ω₂ => Good₁ ω₁ ∧ Bad ω₁ ω₂)]
    calc
      unifAvg (fun ω₁ => unifProb (fun ω₂ => Good₁ ω₁ ∧ Bad ω₁ ω₂))
          ≤ unifAvg (fun _ : Ω₁ => δ) := unifAvg_le_of_pointwise fun ω₁ => by
            by_cases hg : Good₁ ω₁
            · exact (unifProb_mono fun ω₂ h => h.2).trans (hcond ω₁ hg)
            · have hz : unifProb (fun ω₂ : Ω₂ => Good₁ ω₁ ∧ Bad ω₁ ω₂) = 0 :=
                (unifProb_congr fun _ => ⟨fun h => absurd h.1 hg, False.elim⟩).trans unifProb_false
              rw [hz]; exact hδ
      _ = δ := unifAvg_const δ
  linarith

/-- Exact product formula for `T` independent uniform trials all satisfying `Fail`. -/
theorem unifProb_forall_pi {Ω : Type*} [Fintype Ω] (T : ℕ) (Fail : Ω → Prop) :
    unifProb (fun ωs : Fin T → Ω => ∀ t : Fin T, Fail (ωs t)) = (unifProb Fail) ^ T := by
  classical
  rw [unifProb_eq_unifAvg (fun ωs : Fin T → Ω => ∀ t : Fin T, Fail (ωs t)),
    unifProb_eq_unifAvg Fail]
  unfold unifAvg
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, div_pow]
  congr 1
  have hterm : ∀ ωs : Fin T → Ω,
      (if ∀ t : Fin T, Fail (ωs t) then (1 : ℝ) else 0) =
      ∏ t : Fin T, (if Fail (ωs t) then (1 : ℝ) else 0) := fun ωs => by
    by_cases h : ∀ t : Fin T, Fail (ωs t)
    · simp [h]
    · simp only [h, ↓reduceIte]
      push Not at h
      obtain ⟨t, ht⟩ := h
      exact (Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht])).symm
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (_ : Fin T) (ω : Ω) => if Fail ω then (1 : ℝ) else 0)]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Exponential failure bound across `T` independent uniform trials. -/
theorem unifProb_forall_pi_exp_le {Ω : Type*} [Fintype Ω] [Nonempty Ω] (T : ℕ)
    (Succ : Ω → Prop) {p0 : ℝ} (hp0 : p0 ≤ unifProb Succ) :
    unifProb (fun ωs : Fin T → Ω => ∀ t : Fin T, ¬ Succ (ωs t)) ≤
      Real.exp (-p0 * (T : ℝ)) := by
  rw [unifProb_forall_pi T (fun ω => ¬ Succ ω), unifProb_compl Succ]
  exact independent_trials_failure_le hp0 (unifProb_le_one Succ) T

/-! ### Part 3: Exact Uniform Pushforwards Along Modular Reductions -/

/-- Uniform pushforward along an equivalence `e : Ω₁ ≃ Ω₂`. -/
lemma unifAvg_equiv {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (e : Ω₁ ≃ Ω₂) (f : Ω₂ → ℝ) :
    unifAvg (fun ω => f (e ω)) = unifAvg f := by
  unfold unifAvg
  rw [Fintype.card_congr e, Fintype.sum_equiv e _ _ (fun _ => rfl)]

lemma unifProb_equiv {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (e : Ω₁ ≃ Ω₂) (E : Ω₂ → Prop) :
    unifProb (fun ω => E (e ω)) = unifProb E := by
  classical
  rw [unifProb_eq_unifAvg (fun ω => E (e ω)), unifProb_eq_unifAvg E]
  exact unifAvg_equiv e (fun ω => if E ω then (1 : ℝ) else 0)

/-- Exact uniform pushforward from `Fin M` to `Fin m` via `x ↦ x.val % m` whenever `m ∣ M`. -/
theorem unifAvg_fin_mod_dvd {M m : ℕ} (hm : 0 < m) (hM : 0 < M) (hdvd : m ∣ M)
    (f : Fin m → ℝ) :
    unifAvg (fun x : Fin M => f ⟨x.val % m, Nat.mod_lt _ hm⟩) = unifAvg f := by
  obtain ⟨q, hq⟩ := hdvd
  have hqpos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with rfl | hp
    · simp at hq; omega
    · exact hp
  let e : Fin M ≃ Fin q × Fin m :=
    { toFun := fun x =>
        (⟨x.val / m, by
            have hlt : x.val < m * q := hq ▸ x.isLt
            exact (Nat.div_lt_iff_lt_mul hm).mpr (by simpa [mul_comm] using hlt)⟩,
         ⟨x.val % m, Nat.mod_lt _ hm⟩)
      invFun := fun p =>
        ⟨p.1.val * m + p.2.val, by
          rw [hq]
          have h1 : p.1.val + 1 ≤ q := p.1.isLt
          have h2 : p.2.val < m := p.2.isLt
          nlinarith⟩
      left_inv := fun x => Fin.ext (by
        dsimp
        have := Nat.div_add_mod x.val m
        linarith)
      right_inv := fun p => by
        ext
        · dsimp
          rw [mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt p.2.isLt, add_zero]
        · dsimp
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt] }
  have hcomp : (fun x : Fin M => f ⟨x.val % m, Nat.mod_lt _ hm⟩) =
      fun x : Fin M => (fun p : Fin q × Fin m => f p.2) (e x) := rfl
  rw [hcomp, unifAvg_equiv e (fun p : Fin q × Fin m => f p.2),
    unifAvg_prod (fun (_ : Fin q) (y : Fin m) => f y)]
  have : Nonempty (Fin q) := ⟨⟨0, hqpos⟩⟩
  exact unifAvg_const (unifAvg f)

lemma unifProb_fin_mod_dvd {M m : ℕ} (hm : 0 < m) (hM : 0 < M) (hdvd : m ∣ M)
    (E : Fin m → Prop) :
    unifProb (fun x : Fin M => E ⟨x.val % m, Nat.mod_lt _ hm⟩) = unifProb E := by
  classical
  rw [unifProb_eq_unifAvg (fun x : Fin M => E ⟨x.val % m, Nat.mod_lt _ hm⟩),
    unifProb_eq_unifAvg E]
  exact unifAvg_fin_mod_dvd hm hM hdvd (fun y => if E y then (1 : ℝ) else 0)

/-- Transparent equivalence `Fin m ≃ ZMod m` sending `x ↦ (x.val : ZMod m)`. -/
def finToZModEquiv (m : ℕ) [NeZero m] : Fin m ≃ ZMod m where
  toFun x := (x.val : ZMod m)
  invFun z := ⟨z.val, z.val_lt⟩
  left_inv x := Fin.ext (ZMod.val_natCast_of_lt x.isLt)
  right_inv z := ZMod.natCast_zmod_val z

/-- Exact uniform pushforward from `ZMod M` to `ZMod m` via `ZMod.castHom` whenever `m ∣ M`. -/
theorem unifAvg_zmod_cast_dvd {M m : ℕ} [NeZero M] [NeZero m] (hdvd : m ∣ M)
    (f : ZMod m → ℝ) :
    unifAvg (fun x : ZMod M => f (ZMod.castHom hdvd (ZMod m) x)) = unifAvg f := by
  let eM : Fin M ≃ ZMod M := finToZModEquiv M
  let em : Fin m ≃ ZMod m := finToZModEquiv m
  have h1 : unifAvg (fun x : ZMod M => f (ZMod.castHom hdvd (ZMod m) x)) =
      unifAvg (fun x : Fin M => f (ZMod.castHom hdvd (ZMod m) (eM x))) :=
    (unifAvg_equiv eM (fun x : ZMod M => f (ZMod.castHom hdvd (ZMod m) x))).symm
  rw [h1]
  have hcompat : ∀ x : Fin M,
      ZMod.castHom hdvd (ZMod m) (eM x) = em ⟨x.val % m, Nat.mod_lt _ (NeZero.pos m)⟩ := by
    intro x
    change ZMod.castHom hdvd (ZMod m) (x.val : ZMod M) = ((x.val % m : ℕ) : ZMod m)
    rw [map_natCast, ZMod.natCast_mod]
  simp_rw [hcompat]
  rw [unifAvg_fin_mod_dvd (NeZero.pos m) (NeZero.pos M) hdvd (fun y => f (em y))]
  exact unifAvg_equiv em f

/-- Exact uniform pushforward on coordinatewise function spaces `(Fin k → Fin M) → (Fin k → Fin m)`
whenever `m ∣ M`. -/
theorem unifAvg_pi_fin_mod_dvd {k M m : ℕ} (hm : 0 < m) (hM : 0 < M) (hdvd : m ∣ M)
    (f : (Fin k → Fin m) → ℝ) :
    unifAvg (fun x : Fin k → Fin M => f (fun i => ⟨(x i).val % m, Nat.mod_lt _ hm⟩)) =
      unifAvg f := by
  induction k with
  | zero =>
    let e0 : (Fin 0 → Fin M) ≃ (Fin 0 → Fin m) :=
      { toFun := fun _ i => Fin.elim0 i
        invFun := fun _ i => Fin.elim0 i
        left_inv := fun x => funext fun i => Fin.elim0 i
        right_inv := fun y => funext fun i => Fin.elim0 i }
    have hEq : (fun x : Fin 0 → Fin M => f (fun i => ⟨(x i).val % m, Nat.mod_lt _ hm⟩)) =
        fun x => f (e0 x) := funext fun x => congrArg f (funext fun i => Fin.elim0 i)
    rw [hEq, unifAvg_equiv e0]
  | succ k ih =>
    let eM : (Fin (k + 1) → Fin M) ≃ Fin M × (Fin k → Fin M) := (Fin.consEquiv _).symm
    let em : (Fin (k + 1) → Fin m) ≃ Fin m × (Fin k → Fin m) := (Fin.consEquiv _).symm
    have hL := unifAvg_equiv eM.symm (fun x : Fin (k + 1) → Fin M =>
      f (fun i => ⟨(x i).val % m, Nat.mod_lt _ hm⟩))
    have hR := unifAvg_equiv em.symm f
    rw [← hL, ← hR]
    rw [unifAvg_prod (fun (a : Fin M) (b : Fin k → Fin M) =>
      f (fun i => ⟨(eM.symm (a, b) i).val % m, Nat.mod_lt _ hm⟩))]
    rw [unifAvg_prod (fun (a : Fin m) (b : Fin k → Fin m) => f (em.symm (a, b)))]
    have hred : ∀ (a : Fin M) (b : Fin k → Fin M),
        (fun i : Fin (k + 1) => ⟨(eM.symm (a, b) i).val % m, Nat.mod_lt _ hm⟩) =
        em.symm (⟨a.val % m, Nat.mod_lt _ hm⟩, fun j => ⟨(b j).val % m, Nat.mod_lt _ hm⟩) := by
      intro a b
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [eM, em]
      · simp [eM, em]
    simp_rw [hred]
    have hinner : ∀ a : Fin M,
        unifAvg (fun b : Fin k → Fin M =>
          f (em.symm (⟨a.val % m, Nat.mod_lt _ hm⟩, fun j => ⟨(b j).val % m, Nat.mod_lt _ hm⟩))) =
        unifAvg (fun b : Fin k → Fin m => f (em.symm (⟨a.val % m, Nat.mod_lt _ hm⟩, b))) :=
      fun a => ih (fun b => f (em.symm (⟨a.val % m, Nat.mod_lt _ hm⟩, b)))
    simp_rw [hinner]
    exact unifAvg_fin_mod_dvd hm hM hdvd (fun a : Fin m => unifAvg (fun b => f (em.symm (a, b))))

/-- Exact uniform pushforward on `(Fin k → ZMod M) → (Fin k → ZMod m)` whenever `m ∣ M`. -/
theorem unifAvg_pi_zmod_cast_dvd {k M m : ℕ} [NeZero M] [NeZero m] (hdvd : m ∣ M)
    (f : (Fin k → ZMod m) → ℝ) :
    unifAvg (fun x : Fin k → ZMod M => f (fun i => ZMod.castHom hdvd (ZMod m) (x i))) =
      unifAvg f := by
  let eM : (Fin k → Fin M) ≃ (Fin k → ZMod M) := Equiv.piCongrRight (fun _ => finToZModEquiv M)
  let em : (Fin k → Fin m) ≃ (Fin k → ZMod m) := Equiv.piCongrRight (fun _ => finToZModEquiv m)
  rw [← unifAvg_equiv eM (fun x : Fin k → ZMod M =>
    f (fun i => ZMod.castHom hdvd (ZMod m) (x i))), ← unifAvg_equiv em f]
  have hcompat : ∀ x : Fin k → Fin M,
      (fun i => ZMod.castHom hdvd (ZMod m) (eM x i)) =
      em (fun i => ⟨(x i).val % m, Nat.mod_lt _ (NeZero.pos m)⟩) := by
    intro x; funext i
    change ZMod.castHom hdvd (ZMod m) ((x i).val : ZMod M) = (((x i).val % m : ℕ) : ZMod m)
    rw [map_natCast, ZMod.natCast_mod]
  simp_rw [hcompat]
  exact unifAvg_pi_fin_mod_dvd (NeZero.pos m) (NeZero.pos M) hdvd (fun y => f (em y))

lemma unifProb_pi_zmod_cast_dvd {k M m : ℕ} [NeZero M] [NeZero m] (hdvd : m ∣ M)
    (E : (Fin k → ZMod m) → Prop) :
    unifProb (fun x : Fin k → ZMod M => E (fun i => ZMod.castHom hdvd (ZMod m) (x i))) =
      unifProb E := by
  classical
  rw [unifProb_eq_unifAvg (fun x : Fin k → ZMod M =>
      E (fun i => ZMod.castHom hdvd (ZMod m) (x i))),
    unifProb_eq_unifAvg E]
  exact unifAvg_pi_zmod_cast_dvd hdvd (fun y => if E y then (1 : ℝ) else 0)

/-- Exact uniform pushforward from `Fin M` to `(ZMod P)ˣ` via `x ↦ (x.val % (P - 1) + 1 : ZMod P)`
for prime `P` whenever `(P - 1) ∣ M`. -/
def finToZModUnit {P : ℕ} [Fact P.Prime] (x : Fin (P - 1)) : (ZMod P)ˣ :=
  Units.mk0 ((x.val + 1 : ℕ) : ZMod P) (by
    intro h0
    have hP : 2 ≤ P := (Fact.out : P.Prime).two_le
    have hlt : x.val + 1 < P := by have := x.isLt; omega
    have hval := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hval
    omega)

lemma finToZModUnit_bijective {P : ℕ} [Fact P.Prime] :
    Function.Bijective (@finToZModUnit P _) := by
  have hinj : Function.Injective (@finToZModUnit P _) := by
    intro a b hab
    have hval : ((a.val + 1 : ℕ) : ZMod P) = ((b.val + 1 : ℕ) : ZMod P) :=
      congrArg Units.val hab
    have hP : 2 ≤ P := (Fact.out : P.Prime).two_le
    have ha : a.val + 1 < P := by have := a.isLt; omega
    have hb : b.val + 1 < P := by have := b.isLt; omega
    have hv := congrArg ZMod.val hval
    rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv
    exact Fin.ext (by omega)
  refine ⟨hinj, ?_⟩
  have hcard : Fintype.card (Fin (P - 1)) = Fintype.card (ZMod P)ˣ := by
    rw [Fintype.card_fin, ZMod.card_units P]
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩ |>.2

lemma unifProb_fin_mod_zmodUnits {P M : ℕ} [Fact P.Prime] (hM : 0 < M)
    (hdvd : (P - 1) ∣ M) (E : (ZMod P)ˣ → Prop) :
    unifProb (fun x : Fin M => E (finToZModUnit ⟨x.val % (P - 1),
      Nat.mod_lt _ (Nat.sub_pos_of_lt (Fact.out : P.Prime).one_lt)⟩)) = unifProb E := by
  have hPm : 0 < P - 1 := Nat.sub_pos_of_lt (Fact.out : P.Prime).one_lt
  rw [unifProb_fin_mod_dvd hPm hM hdvd (fun y : Fin (P - 1) => E (finToZModUnit y))]
  exact unifProb_equiv (Equiv.ofBijective finToZModUnit finToZModUnit_bijective) E

/-! ### Part 4: Totient Bound, Primitive-Root Finder & Concrete BSGS Discrete Log -/

/-- Elementary telescoping lower bound on Euler's totient:
for every `2 ≤ m < 2^B`, `(m.totient : ℝ) / (m : ℝ) ≥ 1 / (B : ℝ)`. -/
theorem totient_div_ge_of_lt_two_pow {m B : ℕ} (hm : 2 ≤ m) (hB : m < 2 ^ B) :
    (1 : ℝ) / (B : ℝ) ≤ (m.totient : ℝ) / (m : ℝ) := by
  have hm0 : m ≠ 0 := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hk_lt : m.primeFactors.card < B := card_primeFactors_lt_of_lt_two_pow hm0 hB
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
  set k := m.primeFactors.card
  let emb : Fin k ↪o ℕ := m.primeFactors.orderEmbOfFin rfl
  have hemb_mem : ∀ j : Fin k, emb j ∈ m.primeFactors := fun j =>
    Finset.orderEmbOfFin_mem m.primeFactors rfl j
  have hemb_ge : ∀ j : Fin k, j.val + 2 ≤ emb j := by
    intro ⟨j, hj⟩
    induction j with
    | zero =>
      exact (Nat.prime_of_mem_primeFactors (hemb_mem ⟨0, hj⟩)).two_le
    | succ j ih =>
      have hprev := ih (by omega)
      have hlt : emb ⟨j, by omega⟩ < emb ⟨j + 1, hj⟩ := emb.strictMono (by simp)
      dsimp at hprev ⊢
      omega
  have htot_eq : (m.totient : ℝ) / (m : ℝ) =
      ∏ p ∈ m.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have hq := Nat.totient_eq_mul_prod_factors m
    have hR : (m.totient : ℝ) = (m : ℝ) * ∏ p ∈ m.primeFactors, (1 - (p : ℝ)⁻¹) := by
      have hcast := congrArg (Rat.cast (K := ℝ)) hq
      simpa using hcast
    rw [hR, mul_div_cancel_left₀ _ hm_pos.ne']
  rw [htot_eq]
  have hprod_eq : ∏ p ∈ m.primeFactors, (1 - (p : ℝ)⁻¹) =
      ∏ j : Fin k, (1 - (emb j : ℝ)⁻¹) := by
    symm
    refine Finset.prod_nbij (fun j : Fin k => emb j) (fun j _ => hemb_mem j)
      (fun a _ b _ h => emb.injective h) ?_ (fun _ _ => rfl)
    intro p hp
    have hrange := Finset.range_orderEmbOfFin m.primeFactors rfl
    have hp' : p ∈ Set.range emb := by simpa [emb, hrange] using hp
    rcases hp' with ⟨j, rfl⟩
    exact ⟨j, Finset.mem_univ j, rfl⟩
  rw [hprod_eq]
  have hterm_ge : ∀ j : Fin k, ((j.val + 1 : ℕ) : ℝ) / ((j.val + 2 : ℕ) : ℝ) ≤
      1 - (emb j : ℝ)⁻¹ := by
    intro j
    have hge : ((j.val + 2 : ℕ) : ℝ) ≤ (emb j : ℝ) := by exact_mod_cast hemb_ge j
    have hpos1 : (0 : ℝ) < ((j.val + 2 : ℕ) : ℝ) := by positivity
    have hinv : (emb j : ℝ)⁻¹ ≤ (((j.val + 2 : ℕ) : ℝ))⁻¹ :=
      inv_anti₀ hpos1 hge
    have hid : ((j.val + 1 : ℕ) : ℝ) / ((j.val + 2 : ℕ) : ℝ) =
        1 - (((j.val + 2 : ℕ) : ℝ))⁻¹ := by
      push_cast
      field_simp [hpos1.ne']
      ring
    linarith
  have htele : ∏ j : Fin k, (((j.val + 1 : ℕ) : ℝ) / ((j.val + 2 : ℕ) : ℝ)) =
      (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
    clear hemb_ge hterm_ge hprod_eq emb hemb_mem hk_lt
    induction k with
    | zero => simp
    | succ r ih =>
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      have hr : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
      have hr2 : (0 : ℝ) < ((r + 2 : ℕ) : ℝ) := by positivity
      field_simp [hr.ne', hr2.ne']
  have hprod_le : ∀ {r : ℕ} (f g : Fin r → ℝ), (∀ j, 0 ≤ f j) → (∀ j, f j ≤ g j) →
      ∏ j : Fin r, f j ≤ ∏ j : Fin r, g j := by
    intro r f g hf hfg
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
      exact mul_le_mul (ih (fun j => f j.castSucc) (fun j => g j.castSucc)
          (fun j => hf _) (fun j => hfg _))
        (hfg (Fin.last r)) (hf (Fin.last r))
        (Finset.prod_nonneg fun j _ => (hf _).trans (hfg _))
  have hprod_ge : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ ∏ j : Fin k, (1 - (emb j : ℝ)⁻¹) := by
    rw [← htele]
    exact hprod_le _ _ (fun j => by positivity) hterm_ge
  have hkB : ((k + 1 : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast (show k + 1 ≤ B by omega)
  have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  exact (one_div_le_one_div_of_le hkpos hkB).trans hprod_ge

/-- Computable primitive-root test on `ZMod P`: checks `g ≠ 0` and `g^((P - 1)/q) ≠ 1` for every
prime factor `q` of `P - 1`. -/
def isPrimRoot (P : ℕ) (g : ZMod P) : Bool :=
  decide (g ≠ 0) && (P - 1).primeFactorsList.all (fun q => decide (g ^ ((P - 1) / q) ≠ 1))

/-- Equivalence between `isPrimRoot P g = true` and `orderOf (Units.mk0 g hg) = P - 1` for prime
`P`. -/
theorem isPrimRoot_iff_orderOf {P : ℕ} [Fact P.Prime] (g : ZMod P) :
    isPrimRoot P g = true ↔ ∃ hg : g ≠ 0, orderOf (Units.mk0 g hg) = P - 1 := by
  have hP : P.Prime := Fact.out
  have hPm : 0 < P - 1 := Nat.sub_pos_of_lt hP.one_lt
  unfold isPrimRoot
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨hg, hall⟩
    refine ⟨hg, ?_⟩
    set u : (ZMod P)ˣ := Units.mk0 g hg
    have hpow : u ^ (P - 1) = 1 := by
      ext
      simp only [Units.val_pow_eq_pow_val, Units.val_one]
      exact ZMod.pow_card_sub_one_eq_one hg
    have hdvd : orderOf u ∣ P - 1 := orderOf_dvd_of_pow_eq_one hpow
    have hord_pos : 0 < orderOf u := Nat.pos_of_dvd_of_pos hdvd hPm
    by_contra hne
    have hlt : orderOf u < P - 1 := lt_of_le_of_ne (Nat.le_of_dvd hPm hdvd) hne
    obtain ⟨m, hm⟩ := hdvd
    have hm_gt1 : 1 < m := by nlinarith
    obtain ⟨q, hq_prime, hqm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    have hq_dvd : q ∣ P - 1 := by
      rw [hm]; exact dvd_mul_of_dvd_right hqm _
    have hq_mem : q ∈ (P - 1).primeFactorsList :=
      (Nat.mem_primeFactorsList hPm.ne').mpr ⟨hq_prime, hq_dvd⟩
    have hord_dvd_div : orderOf u ∣ (P - 1) / q := by
      obtain ⟨r, rfl⟩ := hqm
      have hdiv : (P - 1) / q = orderOf u * r := by
        rw [hm, show orderOf u * (q * r) = q * (orderOf u * r) by ring,
          Nat.mul_div_cancel_left _ hq_prime.pos]
      rw [hdiv]
      exact dvd_mul_right _ _
    have h1 : u ^ ((P - 1) / q) = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_dvd_div
    have h1g : g ^ ((P - 1) / q) = 1 := by
      have := congrArg Units.val h1
      simpa [u] using this
    exact hall q hq_mem h1g
  · rintro ⟨hg, hord⟩
    refine ⟨hg, fun q hq => ?_⟩
    obtain ⟨hq_prime, hq_dvd⟩ := (Nat.mem_primeFactorsList hPm.ne').mp hq
    have hlt : (P - 1) / q < P - 1 := Nat.div_lt_self hPm hq_prime.one_lt
    have hpos : 0 < (P - 1) / q := Nat.div_pos (Nat.le_of_dvd hPm hq_dvd) hq_prime.pos
    intro h1g
    have h1u : (Units.mk0 g hg) ^ ((P - 1) / q) = 1 := by
      ext; simpa using h1g
    have hdvd := orderOf_dvd_of_pow_eq_one h1u
    rw [hord] at hdvd
    have := Nat.le_of_dvd hpos hdvd
    omega

/-- Concrete primitive-root selector over `R` candidate group elements `cands : Fin R → ZMod P`. -/
def findPrimRoot (P : ℕ) {R : ℕ} (cands : Fin R → ZMod P) : ZMod P :=
  match (List.finRange R).find? (fun j => isPrimRoot P (cands j)) with
  | some j => cands j
  | none => 1

lemma findPrimRoot_isPrimRoot_of_exists {P R : ℕ} (cands : Fin R → ZMod P)
    (hex : ∃ j : Fin R, isPrimRoot P (cands j) = true) :
    isPrimRoot P (findPrimRoot P cands) = true := by
  unfold findPrimRoot
  cases hfind : (List.finRange R).find? (fun j => isPrimRoot P (cands j)) with
  | some j =>
    simpa using List.find?_some hfind
  | none =>
    obtain ⟨j, hj⟩ := hex
    have hmem : j ∈ List.finRange R := List.mem_finRange j
    have hfalse := List.find?_eq_none.mp hfind j hmem
    simp [hj] at hfalse

/-- Failure probability of `findPrimRoot` on `R` independent uniform candidates in `(ZMod P)ˣ`
(realized via modular reduction from `Fin R → Fin M` with `(P - 1) ∣ M`):
for prime `P` with `3 ≤ P < 2^(L + 1)`, failure probability is at most `exp(-R / (L + 1))`. -/
theorem findPrimRoot_fail_prob_le {P L R M : ℕ} [Fact P.Prime] (hP3 : 3 ≤ P)
    (hPL : P < 2 ^ (L + 1)) (hM : 0 < M) (hdvd : (P - 1) ∣ M) :
    unifProb (fun c : Fin R → Fin M =>
        isPrimRoot P (findPrimRoot P (fun j =>
          (finToZModUnit (P := P) ⟨(c j).val % (P - 1),
            Nat.mod_lt _ (Nat.sub_pos_of_lt (Fact.out : P.Prime).one_lt)⟩ : ZMod P))) ≠ true) ≤
      Real.exp (-(R : ℝ) / ((L : ℝ) + 1)) := by
  have hPm : 0 < P - 1 := Nat.sub_pos_of_lt (Fact.out : P.Prime).one_lt
  have hfail_sub : ∀ c : Fin R → Fin M,
      isPrimRoot P (findPrimRoot P (fun j =>
        (finToZModUnit (P := P) ⟨(c j).val % (P - 1), Nat.mod_lt _ hPm⟩ : ZMod P))) ≠ true →
      ∀ j : Fin R, ¬ (isPrimRoot P
        (finToZModUnit (P := P) ⟨(c j).val % (P - 1), Nat.mod_lt _ hPm⟩ : ZMod P) = true) := by
    intro c hfail j hj
    exact hfail (findPrimRoot_isPrimRoot_of_exists _ ⟨j, hj⟩)
  refine (unifProb_mono hfail_sub).trans ?_
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have hsingle : (1 : ℝ) / ((L : ℝ) + 1) ≤
      unifProb (fun x : Fin M => isPrimRoot P
        (finToZModUnit (P := P) ⟨x.val % (P - 1), Nat.mod_lt _ hPm⟩ : ZMod P) = true) := by
    rw [unifProb_fin_mod_zmodUnits hM hdvd (fun u : (ZMod P)ˣ => isPrimRoot P (u : ZMod P) = true)]
    have hiff : ∀ u : (ZMod P)ˣ,
        (isPrimRoot P (u : ZMod P) = true) ↔ orderOf u = P - 1 := fun u => by
      rw [isPrimRoot_iff_orderOf]
      constructor
      · rintro ⟨hu, hord⟩
        have heq : Units.mk0 (u : ZMod P) hu = u := by ext; rfl
        rwa [heq] at hord
      · intro hord
        refine ⟨u.ne_zero, ?_⟩
        have heq : Units.mk0 (u : ZMod P) u.ne_zero = u := by ext; rfl
        rwa [heq]
    rw [unifProb_congr hiff]
    classical
    rw [unifProb_eq_card_div (fun u : (ZMod P)ˣ => orderOf u = P - 1), ZMod.card_units P]
    have hcard : (Finset.univ.filter (fun u : (ZMod P)ˣ => orderOf u = P - 1)).card =
        (P - 1).totient := by
      have htot := IsCyclic.card_orderOf_eq_totient (α := (ZMod P)ˣ) (d := P - 1)
        (by rw [ZMod.card_units P])
      convert htot using 2
    rw [hcard]
    have htot_lb := totient_div_ge_of_lt_two_pow (m := P - 1) (B := L + 1) (by omega) (by omega)
    simpa [Nat.cast_add, Nat.cast_one] using htot_lb
  have hexp := unifProb_forall_pi_exp_le R
    (fun x : Fin M => isPrimRoot P
      (finToZModUnit (P := P) ⟨x.val % (P - 1), Nat.mod_lt _ hPm⟩ : ZMod P) = true) hsingle
  refine hexp.trans_eq ?_
  congr 1; ring

/-- Concrete Baby-Step Giant-Step discrete logarithm in `(ZMod P)ˣ`:
searches baby steps `j < S` and giant steps `i < S` (`S = Nat.sqrt P + 1`) for
`x * (g⁻¹ ^ S) ^ i = g ^ j` and returns `(i * S + j) % (P - 1)`. -/
def bsgsDlog (P : ℕ) (g x : ZMod P) : ℕ :=
  let S := Nat.sqrt P + 1
  let gInvS := (g⁻¹) ^ S
  let baby := (List.finRange S).map (fun j => (g ^ j.val, j.val))
  match (List.finRange S).findSome? (fun i =>
    match baby.find? (fun p => decide (p.1 = x * gInvS ^ i.val)) with
    | some p => some ((i.val * S + p.2) % (P - 1))
    | none => none) with
  | some e => e
  | none => 0

/-- Exact soundness and completeness of concrete BSGS discrete log `bsgsDlog`:
for any prime `P`, primitive root `g` (`isPrimRoot P g = true`), and nonzero `x : ZMod P`,
`g ^ (bsgsDlog P g x) = x` and `bsgsDlog P g x < P - 1`. ZERO factoring of `x`! -/
theorem bsgsDlog_spec {P : ℕ} [Fact P.Prime] {g x : ZMod P}
    (hg : isPrimRoot P g = true) (hx : x ≠ 0) :
    g ^ (bsgsDlog P g x) = x ∧ bsgsDlog P g x < P - 1 := by
  have hP : P.Prime := Fact.out
  have hPm : 0 < P - 1 := Nat.sub_pos_of_lt hP.one_lt
  obtain ⟨hg0, hord⟩ := (isPrimRoot_iff_orderOf g).mp hg
  set u : (ZMod P)ˣ := Units.mk0 g hg0
  set ux : (ZMod P)ˣ := Units.mk0 x hx
  set S : ℕ := Nat.sqrt P + 1
  have hSpos : 0 < S := Nat.succ_pos _
  have hS2 : P < S * S := Nat.lt_succ_sqrt P
  -- Because `orderOf u = P - 1 = Fintype.card (ZMod P)ˣ`, `u` generates `(ZMod P)ˣ`:
  have hpow_surj : ∃ e < P - 1, g ^ e = x := by
    have hinj : Set.InjOn (fun k : ℕ => u ^ k) (Finset.range (P - 1)) := by
      intro a ha b hb hab
      have ha' : a < orderOf u := by rw [hord]; exact Finset.mem_range.mp ha
      have hb' : b < orderOf u := by rw [hord]; exact Finset.mem_range.mp hb
      exact pow_injOn_Iio_orderOf ha' hb' hab
    have himg : ((Finset.range (P - 1)).image (fun k => u ^ k)) = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [Finset.card_image_of_injOn hinj, Finset.card_range, ZMod.card_units P]
    have hmem : ux ∈ (Finset.range (P - 1)).image (fun k => u ^ k) := by
      rw [himg]; exact Finset.mem_univ ux
    rcases Finset.mem_image.mp hmem with ⟨e, he, hpow⟩
    refine ⟨e, Finset.mem_range.mp he, ?_⟩
    have := congrArg Units.val hpow
    simpa [u, ux] using this
  have hfermat : g ^ (P - 1) = 1 := ZMod.pow_card_sub_one_eq_one hg0
  have hpow_mod : ∀ m : ℕ, g ^ (m % (P - 1)) = g ^ m := fun m => by
    conv_rhs => rw [← Nat.div_add_mod m (P - 1)]
    rw [pow_add, pow_mul, hfermat, one_pow, one_mul]
  have hinv_mul : g * g⁻¹ = 1 := mul_inv_cancel₀ hg0
  -- Check the concrete `findSome?` loop inside `bsgsDlog`:
  unfold bsgsDlog
  dsimp only
  set baby := (List.finRange S).map (fun j => (g ^ j.val, j.val))
  set step : Fin S → Option ℕ := fun i =>
    match baby.find? (fun p => decide (p.1 = x * (g⁻¹ ^ S) ^ i.val)) with
    | some p => some ((i.val * S + p.2) % (P - 1))
    | none => none
  cases hres : (List.finRange S).findSome? step with
  | some e =>
    obtain ⟨i, _, hi⟩ := List.exists_of_findSome?_eq_some hres
    dsimp only [step] at hi
    cases hbaby : baby.find? (fun p => decide (p.1 = x * (g⁻¹ ^ S) ^ i.val)) with
    | none =>
      rw [hbaby] at hi
      cases hi
    | some p =>
      rw [hbaby] at hi
      injection hi with hi
      have hmem := List.mem_of_find?_eq_some hbaby
      have hpred := List.find?_some hbaby
      simp only [decide_eq_true_eq] at hpred
      rcases List.mem_map.mp hmem with ⟨j, _, rfl⟩
      dsimp only at hpred hi
      rw [← hi]
      refine ⟨?_, Nat.mod_lt _ hPm⟩
      rw [hpow_mod, pow_add, pow_mul, hpred]
      have hcancel : (g ^ S) ^ i.val * (g⁻¹ ^ S) ^ i.val = 1 := by
        rw [← mul_pow, ← mul_pow, hinv_mul, one_pow, one_pow]
      calc
        (g ^ i.val) ^ S * (x * (g⁻¹ ^ S) ^ i.val)
            = x * ((g ^ S) ^ i.val * (g⁻¹ ^ S) ^ i.val) := by
              rw [← pow_mul, mul_comm i.val S, pow_mul]; ring
        _ = x * 1 := by rw [hcancel]
        _ = x := mul_one x
  | none =>
    exfalso
    obtain ⟨e, he_lt, he_pow⟩ := hpow_surj
    have he_lt2 : e < S * S := lt_trans (lt_trans he_lt (Nat.sub_lt hP.pos one_pos)) hS2
    let i0 : Fin S := ⟨e / S, (Nat.div_lt_iff_lt_mul hSpos).mpr he_lt2⟩
    let j0 : Fin S := ⟨e % S, Nat.mod_lt e hSpos⟩
    have hnone_lem : ∀ (l : List (Fin S)) (a : Fin S),
        l.findSome? step = none → a ∈ l → step a = none := by
      intro l a hl ha
      induction l with
      | nil => cases ha
      | cons hd tl ih =>
        simp only [List.findSome?_cons] at hl
        cases hhd : step hd with
        | some v =>
          rw [hhd] at hl
          cases hl
        | none =>
          rw [hhd] at hl
          rcases List.mem_cons.mp ha with rfl | htl
          · exact hhd
          · exact ih hl htl
    have hnone := hnone_lem (List.finRange S) i0 hres (List.mem_finRange i0)
    dsimp only [step] at hnone
    have hmatch : g ^ j0.val = x * (g⁻¹ ^ S) ^ i0.val := by
      have heq : e = S * i0.val + j0.val := (Nat.div_add_mod e S).symm
      rw [← he_pow, heq, pow_add, pow_mul, mul_assoc]
      have hcancel : (g ^ S) ^ i0.val * (g⁻¹ ^ S) ^ i0.val = 1 := by
        rw [← mul_pow, ← mul_pow, hinv_mul, one_pow, one_pow]
      calc
        g ^ j0.val = g ^ j0.val * 1 := (mul_one _).symm
        _ = g ^ j0.val * ((g ^ S) ^ i0.val * (g⁻¹ ^ S) ^ i0.val) := by rw [hcancel]
        _ = (g ^ S) ^ i0.val * (g ^ j0.val * (g⁻¹ ^ S) ^ i0.val) := by ring
    have hj_mem : (g ^ j0.val, j0.val) ∈ baby :=
      List.mem_map.mpr ⟨j0, List.mem_finRange j0, rfl⟩
    cases hbf : baby.find? (fun p => decide (p.1 = x * (g⁻¹ ^ S) ^ i0.val)) with
    | some p =>
      rw [hbf] at hnone
      cases hnone
    | none =>
      have hbad := List.find?_eq_none.mp hbf (g ^ j0.val, j0.val) hj_mem
      simp [hmatch] at hbad

/-- Nonempty dyadic prime pool: equals `primesInDyadic L` whenever `14 ≤ L`, with `{2}` fallback
only for small `L < 14` so the probability space is nonempty for all `n : ℕ`. -/
def dyadicPrimePool (L : ℕ) : Finset ℕ :=
  if 14 ≤ L then primesInDyadic L else {2}

lemma dyadicPrimePool_eq {L : ℕ} (hL : 14 ≤ L) :
    dyadicPrimePool L = primesInDyadic L := by
  unfold dyadicPrimePool
  simp [hL]

lemma dyadicPrimePool_nonempty (L : ℕ) : (dyadicPrimePool L).Nonempty := by
  unfold dyadicPrimePool
  split_ifs with h
  · exact Finset.card_pos.mp (primesInDyadic_card_pos h)
  · exact Finset.singleton_nonempty 2

lemma dyadicPrimePool_prime {L p : ℕ} (hp : p ∈ dyadicPrimePool L) : p.Prime := by
  unfold dyadicPrimePool at hp
  split_ifs at hp with h
  · rw [primesInDyadic_eq_Ioc (by omega)] at hp
    exact (Finset.mem_filter.mp hp).2
  · rw [Finset.mem_singleton.mp hp]; exact Nat.prime_two

lemma dyadicPrimePool_bounds {L p : ℕ} (hL : 14 ≤ L) (hp : p ∈ dyadicPrimePool L) :
    2 ^ L < p ∧ p < 2 ^ (L + 1) ∧ 3 ≤ p := by
  rw [dyadicPrimePool_eq hL, primesInDyadic_eq_Ioc (by omega)] at hp
  obtain ⟨hIoc, hpr⟩ := Finset.mem_filter.mp hp
  obtain ⟨hgt, hle⟩ := Finset.mem_Ioc.mp hIoc
  have h2pow : 2 * 2 ^ L = 2 ^ (L + 1) := by ring
  have hne : p ≠ 2 ^ (L + 1) := by
    intro heq
    have hdvd : 2 ∣ p := by rw [heq]; exact dvd_pow_self 2 (by omega)
    rcases hpr.eq_one_or_self_of_dvd 2 hdvd with h1 | h2
    · omega
    · have : 2 ^ 14 ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hL
      omega
  have hge3 : 3 ≤ p := by
    have : 2 ^ 14 ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hL
    omega
  exact ⟨hgt, lt_of_le_of_ne (h2pow ▸ hle) hne, hge3⟩

/-- Product of all primes in `dyadicPrimePool L` (positive; divisible by every prime in pool). -/
def dyadicPrimeProd (L : ℕ) : ℕ :=
  ∏ p ∈ dyadicPrimePool L, p

lemma dyadicPrimeProd_pos (L : ℕ) : 0 < dyadicPrimeProd L :=
  Finset.prod_pos fun _ hp => (dyadicPrimePool_prime hp).pos

lemma dvd_dyadicPrimeProd {L p : ℕ} (hp : p ∈ dyadicPrimePool L) :
    p ∣ dyadicPrimeProd L :=
  Finset.dvd_prod_of_mem _ hp

/-- Product of `(p - 1)` over all primes in `dyadicPrimePool L` (positive; divisible by `p - 1`). -/
def dyadicPrimeSubOneProd (L : ℕ) : ℕ :=
  ∏ p ∈ dyadicPrimePool L, (p - 1)

lemma dyadicPrimeSubOneProd_pos (L : ℕ) : 0 < dyadicPrimeSubOneProd L :=
  Finset.prod_pos fun _ hp => Nat.sub_pos_of_lt (dyadicPrimePool_prime hp).one_lt

lemma sub_one_dvd_dyadicPrimeSubOneProd {L p : ℕ} (hp : p ∈ dyadicPrimePool L) :
    (p - 1) ∣ dyadicPrimeSubOneProd L :=
  Finset.dvd_prod_of_mem (fun q => q - 1) hp

end Papers.subset_sum_product_0488
