module

/-
Copyright (c) 2026 Jonas Hertner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Hertner
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized Commutative-Monoid Deficiency and Permutation Martingale Variance

This module develops deficiency in full generality for any commutative monoid `(M, *, 1)`
with decidable equality, unifying:
- Additive Subset Sum deficiency over `(Int, +)` (via `Multiplicative Int`), and
- Multiplicative Exact Subset Product deficiency over `(Nat, *)` (M3 Vector 4).

Main results:
- `monoidDeficiency_empty`, `monoidDeficiency_nonneg`, `monoidDeficiency_insert_bounds`,
  `monoidDeficiency_superadd`, `monoidDeficiency_exchange_lipschitz` (Lemma 2.2, unified).
- `perm_prefix_mean_mono` and `perm_prefix_var_le`: finite Doob permutation martingale
  orthogonality and transposition coupling proving `Var(d(V_q)) <= q` (Lemma 2.3, unified).
- `prelim_search_dichotomy`: Chebyshev tail bound for balanced random partitions `(V, V^c)`
  (Proposition 2.4, unified for both Subset Sum and Subset Product).
-/

public section

namespace Papers.subset_sum_product_0488

open scoped BigOperators

/-! ### Part 1: Generalized Commutative-Monoid Deficiency (Lemma 2.2) -/

/-- Support of subset products of `w : Fin n -> M` restricted to coordinate set `V`. -/
@[expose] def monoidSupport {M : Type*} [CommMonoid M] [DecidableEq M] {n : ℕ}
    (w : Fin n → M) (V : Finset (Fin n)) : Finset M :=
  V.powerset.image (fun I => ∏ i ∈ I, w i)

/-- Deficiency `d_M(V) = |V| - log_2 |Sigma_M(V)|`. -/
noncomputable def monoidDeficiency {M : Type*} [CommMonoid M] [DecidableEq M] {n : ℕ}
    (w : Fin n → M) (V : Finset (Fin n)) : ℝ :=
  (V.card : ℝ) - Real.logb 2 ((monoidSupport w V).card : ℝ)

lemma monoidDeficiency_def {M : Type*} [CommMonoid M] [DecidableEq M] {n : ℕ}
    (w : Fin n → M) (V : Finset (Fin n)) :
    monoidDeficiency w V = (V.card : ℝ) - Real.logb 2 ((monoidSupport w V).card : ℝ) := by rfl

lemma one_mem_monoidSupport {M : Type*} [CommMonoid M] [DecidableEq M] {n : ℕ}
    (w : Fin n → M) (V : Finset (Fin n)) : (1 : M) ∈ monoidSupport w V := by
  exact Finset.mem_image.mpr ⟨∅, Finset.empty_mem_powerset V, Finset.prod_empty⟩

lemma monoidSupport_card_pos {M : Type*} [CommMonoid M] [DecidableEq M] {n : ℕ}
    (w : Fin n → M) (V : Finset (Fin n)) : 0 < (monoidSupport w V).card :=
  Finset.card_pos.mpr ⟨1, one_mem_monoidSupport w V⟩

lemma monoidSupport_empty {M : Type*} [CommMonoid M] [DecidableEq M] {n : ℕ}
    (w : Fin n → M) : monoidSupport w ∅ = {1} := by
  ext x
  simp [monoidSupport]

theorem monoidDeficiency_empty {M : Type*} [CommMonoid M] [DecidableEq M] {n : ℕ}
    (w : Fin n → M) : monoidDeficiency w ∅ = 0 := by
  simp [monoidDeficiency, monoidSupport_empty]

lemma monoidSupport_card_le_two_pow {M : Type*} [CommMonoid M] [DecidableEq M] {n : ℕ}
    (w : Fin n → M) (V : Finset (Fin n)) : (monoidSupport w V).card ≤ 2 ^ V.card := by
  calc
    (monoidSupport w V).card ≤ V.powerset.card := Finset.card_image_le
    _ = 2 ^ V.card := Finset.card_powerset V

theorem monoidDeficiency_nonneg {M : Type*} [CommMonoid M] [DecidableEq M] {n : ℕ}
    (w : Fin n → M) (V : Finset (Fin n)) : 0 ≤ monoidDeficiency w V := by
  unfold monoidDeficiency
  have hpos : (0 : ℝ) < ((monoidSupport w V).card : ℝ) :=
    Nat.cast_pos.mpr (monoidSupport_card_pos w V)
  have hle : ((monoidSupport w V).card : ℝ) ≤ (2 : ℝ) ^ V.card := by
    exact_mod_cast monoidSupport_card_le_two_pow w V
  have hlog : Real.logb 2 ((monoidSupport w V).card : ℝ) ≤ (V.card : ℝ) := by
    calc
      Real.logb 2 ((monoidSupport w V).card : ℝ)
          ≤ Real.logb 2 ((2 : ℝ) ^ V.card) :=
            Real.logb_le_logb_of_le (by norm_num) hpos hle
      _ = (V.card : ℝ) := by
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  linarith

lemma monoidSupport_insert {M : Type*} [CommMonoid M] [DecidableEq M] {n : ℕ}
    (w : Fin n → M) {V : Finset (Fin n)} {i : Fin n} (hi : i ∉ V) :
    monoidSupport w (insert i V) =
      monoidSupport w V ∪ (monoidSupport w V).image (fun x => w i * x) := by
  ext y
  simp only [monoidSupport, Finset.mem_union, Finset.mem_image, Finset.mem_powerset]
  constructor
  · rintro ⟨I, hIsub, rfl⟩
    by_cases hiI : i ∈ I
    · right
      refine ⟨∏ j ∈ I.erase i, w j, ⟨I.erase i, ?_, rfl⟩, ?_⟩
      · intro j hj
        have h1 := Finset.mem_erase.mp hj
        rcases Finset.mem_insert.mp (hIsub h1.2) with rfl | hjV
        · exact absurd rfl h1.1
        · exact hjV
      · exact Finset.mul_prod_erase I w hiI
    · left
      refine ⟨I, fun j hj => ?_, rfl⟩
      rcases Finset.mem_insert.mp (hIsub hj) with rfl | hjV
      · exact absurd hj hiI
      · exact hjV
  · rintro (⟨I, hIV, rfl⟩ | ⟨x, ⟨I, hIV, rfl⟩, rfl⟩)
    · exact ⟨I, hIV.trans (Finset.subset_insert i V), rfl⟩
    · refine ⟨insert i I, Finset.insert_subset_insert i hIV, ?_⟩
      have hiI : i ∉ I := fun h => hi (hIV h)
      exact Finset.prod_insert hiI

/-- Lemma 2.2 (insert increment bounds): `0 <= d(V u {i}) - d(V) <= 1`. -/
theorem monoidDeficiency_insert_bounds {M : Type*} [CommMonoid M] [DecidableEq M] {n : ℕ}
    (w : Fin n → M) {V : Finset (Fin n)} {i : Fin n} (hi : i ∉ V) :
    0 ≤ monoidDeficiency w (insert i V) - monoidDeficiency w V ∧
    monoidDeficiency w (insert i V) - monoidDeficiency w V ≤ 1 := by
  have hposV : (0 : ℝ) < ((monoidSupport w V).card : ℝ) :=
    Nat.cast_pos.mpr (monoidSupport_card_pos w V)
  have hcard_ge : (monoidSupport w V).card ≤ (monoidSupport w (insert i V)).card := by
    rw [monoidSupport_insert w hi]
    exact Finset.card_le_card Finset.subset_union_left
  have hcard_le : (monoidSupport w (insert i V)).card ≤ 2 * (monoidSupport w V).card := by
    rw [monoidSupport_insert w hi]
    calc
      (monoidSupport w V ∪ (monoidSupport w V).image (fun x => w i * x)).card
          ≤ (monoidSupport w V).card + ((monoidSupport w V).image (fun x => w i * x)).card :=
            Finset.card_union_le _ _
      _ ≤ (monoidSupport w V).card + (monoidSupport w V).card :=
            Nat.add_le_add_left Finset.card_image_le _
      _ = 2 * (monoidSupport w V).card := by ring
  have hgeR : ((monoidSupport w V).card : ℝ) ≤ ((monoidSupport w (insert i V)).card : ℝ) := by
    exact_mod_cast hcard_ge
  have hleR : ((monoidSupport w (insert i V)).card : ℝ) ≤ 2 * ((monoidSupport w V).card : ℝ) := by
    exact_mod_cast hcard_le
  have hlog_ge : Real.logb 2 ((monoidSupport w V).card : ℝ) ≤
      Real.logb 2 ((monoidSupport w (insert i V)).card : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) hposV hgeR
  have hlog_le : Real.logb 2 ((monoidSupport w (insert i V)).card : ℝ) ≤
      1 + Real.logb 2 ((monoidSupport w V).card : ℝ) := by
    calc
      Real.logb 2 ((monoidSupport w (insert i V)).card : ℝ)
          ≤ Real.logb 2 (2 * ((monoidSupport w V).card : ℝ)) :=
            Real.logb_le_logb_of_le (by norm_num) (lt_of_lt_of_le hposV hgeR) hleR
      _ = Real.logb 2 2 + Real.logb 2 ((monoidSupport w V).card : ℝ) :=
            Real.logb_mul (by norm_num) hposV.ne'
      _ = 1 + Real.logb 2 ((monoidSupport w V).card : ℝ) := by
            rw [Real.logb_self_eq_one (by norm_num)]
  unfold monoidDeficiency
  rw [Finset.card_insert_of_notMem hi]
  push_cast
  constructor <;> linarith

theorem monoidDeficiency_mono {M : Type*} [CommMonoid M] [DecidableEq M] {n : ℕ}
    (w : Fin n → M) {U V : Finset (Fin n)} (hUV : U ⊆ V) :
    monoidDeficiency w U ≤ monoidDeficiency w V := by
  have hdecomp : U ∪ (V \ U) = V := Finset.union_sdiff_of_subset hUV
  rw [← hdecomp]
  have hdisj : Disjoint U (V \ U) := Finset.disjoint_sdiff
  generalize V \ U = S at hdisj ⊢
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have haU : a ∉ U := by
      intro ha
      exact Finset.disjoint_left.mp hdisj ha (Finset.mem_insert_self a s)
    have hdisj' : Disjoint U s :=
      Disjoint.mono_right (Finset.subset_insert a s) hdisj
    have hstep := ih hdisj'
    have hains : a ∉ U ∪ s := by
      simp [haU, has]
    have hinc := (monoidDeficiency_insert_bounds w hains).1
    rw [Finset.union_insert]
    linarith

lemma monoidSupport_union_card_le {M : Type*} [CommMonoid M] [DecidableEq M] {n : ℕ}
    (w : Fin n → M) {U V : Finset (Fin n)} (hUV : Disjoint U V) :
    (monoidSupport w (U ∪ V)).card ≤
      (monoidSupport w U).card * (monoidSupport w V).card := by
  have hsub : monoidSupport w (U ∪ V) ⊆
      (monoidSupport w U ×ˢ monoidSupport w V).image (fun p => p.1 * p.2) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨I, hIsub, rfl⟩
    have hIUV : I ⊆ U ∪ V := Finset.mem_powerset.mp hIsub
    have hpart : (I ∩ U) ∪ (I ∩ V) = I := by
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hIUV]
    have hdisjI : Disjoint (I ∩ U) (I ∩ V) :=
      hUV.mono Finset.inter_subset_right Finset.inter_subset_right
    refine Finset.mem_image.mpr ⟨(∏ i ∈ I ∩ U, w i, ∏ i ∈ I ∩ V, w i), ?_, ?_⟩
    · exact Finset.mem_product.mpr
        ⟨Finset.mem_image.mpr ⟨I ∩ U, Finset.mem_powerset.mpr Finset.inter_subset_right, rfl⟩,
         Finset.mem_image.mpr ⟨I ∩ V, Finset.mem_powerset.mpr Finset.inter_subset_right, rfl⟩⟩
    · rw [← Finset.prod_union hdisjI, hpart]
  calc
    (monoidSupport w (U ∪ V)).card
        ≤ ((monoidSupport w U ×ˢ monoidSupport w V).image (fun p => p.1 * p.2)).card :=
          Finset.card_le_card hsub
    _ ≤ (monoidSupport w U ×ˢ monoidSupport w V).card := Finset.card_image_le
    _ = (monoidSupport w U).card * (monoidSupport w V).card := Finset.card_product _ _

/-- Lemma 2.2 (superadditivity): for disjoint `U, V`, `d(U) + d(V) <= d(U u V)`. -/
theorem monoidDeficiency_superadd {M : Type*} [CommMonoid M] [DecidableEq M] {n : ℕ}
    (w : Fin n → M) {U V : Finset (Fin n)} (hUV : Disjoint U V) :
    monoidDeficiency w U + monoidDeficiency w V ≤ monoidDeficiency w (U ∪ V) := by
  have hposU : (0 : ℝ) < ((monoidSupport w U).card : ℝ) :=
    Nat.cast_pos.mpr (monoidSupport_card_pos w U)
  have hposV : (0 : ℝ) < ((monoidSupport w V).card : ℝ) :=
    Nat.cast_pos.mpr (monoidSupport_card_pos w V)
  have hposUV : (0 : ℝ) < ((monoidSupport w (U ∪ V)).card : ℝ) :=
    Nat.cast_pos.mpr (monoidSupport_card_pos w (U ∪ V))
  have hcardR : ((monoidSupport w (U ∪ V)).card : ℝ) ≤
      ((monoidSupport w U).card : ℝ) * ((monoidSupport w V).card : ℝ) := by
    exact_mod_cast monoidSupport_union_card_le w hUV
  have hlog : Real.logb 2 ((monoidSupport w (U ∪ V)).card : ℝ) ≤
      Real.logb 2 ((monoidSupport w U).card : ℝ) +
        Real.logb 2 ((monoidSupport w V).card : ℝ) := by
    calc
      Real.logb 2 ((monoidSupport w (U ∪ V)).card : ℝ)
          ≤ Real.logb 2 (((monoidSupport w U).card : ℝ) * ((monoidSupport w V).card : ℝ)) :=
            Real.logb_le_logb_of_le (by norm_num) hposUV hcardR
      _ = Real.logb 2 ((monoidSupport w U).card : ℝ) +
            Real.logb 2 ((monoidSupport w V).card : ℝ) :=
            Real.logb_mul hposU.ne' hposV.ne'
  unfold monoidDeficiency
  rw [Finset.card_union_of_disjoint hUV]
  push_cast
  linarith

/-- Superadditivity over a finite family of pairwise disjoint coordinate blocks. -/
theorem monoidDeficiency_sum_biUnion_le {M : Type*} [CommMonoid M] [DecidableEq M] {n : ℕ}
    {ι : Type*} (w : Fin n → M) (s : Finset ι) (B : ι → Finset (Fin n))
    (hdisj : (s : Set ι).PairwiseDisjoint B) :
    ∑ k ∈ s, monoidDeficiency w (B k) ≤ monoidDeficiency w (s.biUnion B) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [monoidDeficiency_empty]
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.biUnion_insert]
    have hdisj_t : (t : Set ι).PairwiseDisjoint B :=
      hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a t))
    have hdisj_at : Disjoint (B a) (t.biUnion B) := by
      rw [Finset.disjoint_biUnion_right]
      intro b hb
      exact hdisj (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hb)
        (fun h => hat (h ▸ hb))
    have h1 := ih hdisj_t
    have h2 := monoidDeficiency_superadd w hdisj_at
    linarith

/-- Lemma 2.2 (1-exchange Lipschitz): exchanging one index changes deficiency by at most `1`. -/
theorem monoidDeficiency_exchange_lipschitz {M : Type*} [CommMonoid M] [DecidableEq M] {n : ℕ}
    (w : Fin n → M) (U : Finset (Fin n)) {i j : Fin n} (hi : i ∉ U) (hj : j ∉ U) :
    |monoidDeficiency w (insert i U) - monoidDeficiency w (insert j U)| ≤ 1 := by
  have hiB := monoidDeficiency_insert_bounds w hi
  have hjB := monoidDeficiency_insert_bounds w hj
  rw [abs_le]
  constructor <;> linarith

/-- Support cardinality identity `|Sigma(V)| = 2^(|V| - d(V))`. -/
theorem monoidSupport_card_eq_two_rpow {M : Type*} [CommMonoid M] [DecidableEq M] {n : ℕ}
    (w : Fin n → M) (V : Finset (Fin n)) :
    ((monoidSupport w V).card : ℝ) = (2 : ℝ) ^ ((V.card : ℝ) - monoidDeficiency w V) := by
  unfold monoidDeficiency
  have hpos : (0 : ℝ) < ((monoidSupport w V).card : ℝ) :=
    Nat.cast_pos.mpr (monoidSupport_card_pos w V)
  have hsimp : (V.card : ℝ) - ((V.card : ℝ) - Real.logb 2 ((monoidSupport w V).card : ℝ)) =
      Real.logb 2 ((monoidSupport w V).card : ℝ) := by ring
  rw [hsimp, Real.rpow_logb (by norm_num) (by norm_num) hpos]

/-! ### Part 2: Finite Permutation Martingale Variance Bound (Lemma 2.3) -/

/-- The `q`-element prefix image `{sigma(0), ..., sigma(q-1)}` of a permutation `sigma`. -/
def permPrefix {n : ℕ} (q : ℕ) (σ : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  (Finset.univ.filter fun k : Fin n => k.val < q).image σ

lemma permPrefix_def {n : ℕ} (q : ℕ) (σ : Equiv.Perm (Fin n)) :
    permPrefix q σ = (Finset.univ.filter fun k : Fin n => k.val < q).image σ := by rfl

lemma card_permPrefix {n : ℕ} {q : ℕ} (hq : q ≤ n) (σ : Equiv.Perm (Fin n)) :
    (permPrefix q σ).card = q := by
  unfold permPrefix
  rw [Finset.card_image_of_injective _ σ.injective]
  have heq : (Finset.univ.filter fun k : Fin n => k.val < q) =
      (Finset.univ : Finset (Fin q)).image
        (fun k : Fin q => (⟨k.val, lt_of_lt_of_le k.isLt hq⟩ : Fin n)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hx
      exact ⟨⟨x.val, hx⟩, rfl⟩
    · rintro ⟨k, rfl⟩
      exact k.isLt
  rw [heq, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) hab)

/-- Permutations agreeing with `sigma` on their first `r` positions. -/
def permFiber {n : ℕ} (r : ℕ) (σ : Equiv.Perm (Fin n)) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun τ : Equiv.Perm (Fin n) => ∀ k : Fin n, k.val < r → σ k = τ k

lemma mem_permFiber_self {n : ℕ} (r : ℕ) (σ : Equiv.Perm (Fin n)) :
    σ ∈ permFiber r σ := by
  simp [permFiber]

lemma permFiber_card_pos {n : ℕ} (r : ℕ) (σ : Equiv.Perm (Fin n)) :
    0 < (permFiber r σ).card :=
  Finset.card_pos.mpr ⟨σ, mem_permFiber_self r σ⟩

lemma mem_permFiber_comm {n : ℕ} {r : ℕ} {σ τ : Equiv.Perm (Fin n)} :
    τ ∈ permFiber r σ ↔ σ ∈ permFiber r τ := by
  simp only [permFiber, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h k hk => (h k hk).symm, fun h k hk => (h k hk).symm⟩

lemma permFiber_eq_of_mem {n : ℕ} {r : ℕ} {σ τ : Equiv.Perm (Fin n)}
    (h : τ ∈ permFiber r σ) : permFiber r τ = permFiber r σ := by
  simp only [permFiber, Finset.mem_filter, Finset.mem_univ, true_and] at h
  ext π
  simp only [permFiber, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hπ k hk => (h k hk).trans (hπ k hk),
         fun hπ k hk => (h k hk).symm.trans (hπ k hk)⟩

lemma permFiber_mono {n : ℕ} {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (σ : Equiv.Perm (Fin n)) :
    permFiber r₂ σ ⊆ permFiber r₁ σ := by
  intro τ hτ
  simp only [permFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
  intro k hk
  exact hτ k (lt_of_lt_of_le hk hr)

lemma permFiber_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permFiber 0 σ = Finset.univ := by
  ext τ
  simp [permFiber]

lemma permPrefix_eq_of_mem_permFiber {n : ℕ} {q : ℕ} {σ τ : Equiv.Perm (Fin n)}
    (h : τ ∈ permFiber q σ) : permPrefix q τ = permPrefix q σ := by
  simp only [permFiber, Finset.mem_filter, Finset.mem_univ, true_and] at h
  ext x
  simp only [permPrefix, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, hk, h k hk⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, hk, (h k hk).symm⟩

/-- All fibers `permFiber r sigma` have the exact same cardinality `(permFiber r 1).card`,
witnessed by left multiplication by `tau * sigma⁻¹`. -/
lemma permFiber_card_eq {n : ℕ} (r : ℕ) (σ τ : Equiv.Perm (Fin n)) :
    (permFiber r σ).card = (permFiber r τ).card := by
  refine Finset.card_bij (fun π _ => (τ * σ⁻¹) * π) ?_ ?_ ?_
  · intro π hπ
    simp only [permFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    intro k hk
    change τ k = τ (σ⁻¹ (π k))
    rw [← hπ k hk]
    simp
  · intro π₁ _ π₂ _ heq
    exact mul_left_cancel heq
  · intro ρ hρ
    refine ⟨(σ * τ⁻¹) * ρ, ?_, ?_⟩
    · simp only [permFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
      intro k hk
      change σ k = σ (τ⁻¹ (ρ k))
      rw [← hρ k hk]
      simp
    · simp [mul_assoc]

/-- Uniform expectation of a real function over `Equiv.Perm (Fin n)`. -/
noncomputable def permMean {n : ℕ} (X : Equiv.Perm (Fin n) → ℝ) : ℝ :=
  (∑ σ : Equiv.Perm (Fin n), X σ) / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)

lemma permMean_def {n : ℕ} (X : Equiv.Perm (Fin n) → ℝ) :
    permMean X = (∑ σ : Equiv.Perm (Fin n), X σ) / (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
  rfl

/-- Uniform variance of a real function over `Equiv.Perm (Fin n)`. -/
noncomputable def permVar {n : ℕ} (X : Equiv.Perm (Fin n) → ℝ) : ℝ :=
  permMean fun σ => (X σ - permMean X) ^ 2

/-- Doob martingale `M_r(sigma) = E[f(permPrefix q) | prefix_r = sigma|_{<r}]`. -/
noncomputable def doobM {n : ℕ} (f : Finset (Fin n) → ℝ) (q r : ℕ)
    (σ : Equiv.Perm (Fin n)) : ℝ :=
  (∑ τ ∈ permFiber r σ, f (permPrefix q τ)) / ((permFiber r σ).card : ℝ)

lemma doobM_zero {n : ℕ} (f : Finset (Fin n) → ℝ) (q : ℕ) (σ : Equiv.Perm (Fin n)) :
    doobM f q 0 σ = permMean (fun τ => f (permPrefix q τ)) := by
  simp [doobM, permMean, permFiber_zero]

lemma doobM_self {n : ℕ} (f : Finset (Fin n) → ℝ) (q : ℕ) (σ : Equiv.Perm (Fin n)) :
    doobM f q q σ = f (permPrefix q σ) := by
  unfold doobM
  have hsum : ∑ τ ∈ permFiber q σ, f (permPrefix q τ) =
      ∑ _τ ∈ permFiber q σ, f (permPrefix q σ) :=
    Finset.sum_congr rfl fun τ hτ => by rw [permPrefix_eq_of_mem_permFiber hτ]
  rw [hsum, Finset.sum_const, nsmul_eq_mul]
  have hne : ((permFiber q σ).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (permFiber_card_pos q σ).ne'
  field_simp [hne]

lemma doobM_eq_of_mem_permFiber {n : ℕ} (f : Finset (Fin n) → ℝ) (q r : ℕ)
    {σ τ : Equiv.Perm (Fin n)} (h : τ ∈ permFiber r σ) :
    doobM f q r τ = doobM f q r σ := by
  unfold doobM
  rw [permFiber_eq_of_mem h]

/-- Tower property for the finite Doob permutation martingale: averaging `M_{r+1}` over
`permFiber r sigma` equals `M_r(sigma)`. -/
lemma sum_permFiber_doobM_succ {n : ℕ} (f : Finset (Fin n) → ℝ) (q r : ℕ)
    (σ : Equiv.Perm (Fin n)) :
    ∑ τ ∈ permFiber r σ, doobM f q (r + 1) τ =
      ((permFiber r σ).card : ℝ) * doobM f q r σ := by
  set c : ℝ := ((permFiber (r + 1) (1 : Equiv.Perm (Fin n))).card : ℝ)
  have hc_pos : 0 < c := Nat.cast_pos.mpr (permFiber_card_pos (r + 1) 1)
  have hcard : ∀ τ : Equiv.Perm (Fin n), ((permFiber (r + 1) τ).card : ℝ) = c := fun τ =>
    Nat.cast_inj.mpr (permFiber_card_eq (r + 1) τ 1)
  have hLHS : c * ∑ τ ∈ permFiber r σ, doobM f q (r + 1) τ =
      ∑ τ ∈ permFiber r σ, ∑ π ∈ permFiber (r + 1) τ, f (permPrefix q π) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    unfold doobM
    rw [hcard τ]
    field_simp [hc_pos.ne']
  have hswap :
      ∑ τ ∈ permFiber r σ, ∑ π ∈ permFiber (r + 1) τ, f (permPrefix q π) =
      ∑ π ∈ permFiber r σ, ∑ τ ∈ permFiber (r + 1) π, f (permPrefix q π) := by
    have hl : ∀ τ ∈ permFiber r σ,
        ∑ π ∈ permFiber (r + 1) τ, f (permPrefix q π) =
        ∑ π ∈ permFiber r σ, if π ∈ permFiber (r + 1) τ then f (permPrefix q π) else 0 := by
      intro τ hτ
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext π
      simp only [Finset.mem_filter]
      exact ⟨fun hπ => ⟨by
          rw [← permFiber_eq_of_mem hτ]; exact permFiber_mono (Nat.le_succ r) τ hπ, hπ⟩,
             fun h => h.2⟩
    have hr : ∀ π ∈ permFiber r σ,
        ∑ τ ∈ permFiber (r + 1) π, f (permPrefix q π) =
        ∑ τ ∈ permFiber r σ, if π ∈ permFiber (r + 1) τ then f (permPrefix q π) else 0 := by
      intro π hπ
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext τ
      simp only [Finset.mem_filter]
      exact ⟨fun hτ => ⟨by rw [← permFiber_eq_of_mem hπ]; exact permFiber_mono (Nat.le_succ r) π hτ,
                        mem_permFiber_comm.mp hτ⟩,
             fun h => mem_permFiber_comm.mpr h.2⟩
    rw [Finset.sum_congr rfl hl, Finset.sum_comm, Finset.sum_congr rfl fun π hπ => (hr π hπ).symm]
  have hRHS : ∑ π ∈ permFiber r σ, ∑ _τ ∈ permFiber (r + 1) π, f (permPrefix q π) =
      c * (((permFiber r σ).card : ℝ) * doobM f q r σ) := by
    have hinner : ∑ π ∈ permFiber r σ, ∑ _τ ∈ permFiber (r + 1) π, f (permPrefix q π) =
        c * ∑ π ∈ permFiber r σ, f (permPrefix q π) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [Finset.sum_const, nsmul_eq_mul, hcard π]
    rw [hinner]
    unfold doobM
    have hne : ((permFiber r σ).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (permFiber_card_pos r σ).ne'
    field_simp [hne]
  have htot : c * ∑ τ ∈ permFiber r σ, doobM f q (r + 1) τ =
      c * (((permFiber r σ).card : ℝ) * doobM f q r σ) :=
    hLHS.trans (hswap.trans hRHS)
  exact mul_left_cancel₀ hc_pos.ne' htot

/-- Martingale difference `Delta_r(sigma) = M_{r+1}(sigma) - M_r(sigma)`. -/
noncomputable def doobDiff {n : ℕ} (f : Finset (Fin n) → ℝ) (q r : ℕ)
    (σ : Equiv.Perm (Fin n)) : ℝ :=
  doobM f q (r + 1) σ - doobM f q r σ

lemma doobDiff_orthog {n : ℕ} (f : Finset (Fin n) → ℝ) (q s r : ℕ) (hsr : s < r) :
    ∑ σ : Equiv.Perm (Fin n), doobDiff f q s σ * doobDiff f q r σ = 0 := by
  set c : ℝ := ((permFiber r (1 : Equiv.Perm (Fin n))).card : ℝ)
  have hc_pos : 0 < c := Nat.cast_pos.mpr (permFiber_card_pos r 1)
  have hcard : ∀ τ : Equiv.Perm (Fin n), ((permFiber r τ).card : ℝ) = c := fun τ =>
    Nat.cast_inj.mpr (permFiber_card_eq r τ 1)
  have hzero : ∑ σ : Equiv.Perm (Fin n), ∑ τ ∈ permFiber r σ,
      doobDiff f q s σ * doobDiff f q r τ = 0 := by
    refine Finset.sum_eq_zero fun σ _ => ?_
    rw [← Finset.mul_sum]
    have hdiff0 : ∑ τ ∈ permFiber r σ, doobDiff f q r τ = 0 := by
      unfold doobDiff
      rw [Finset.sum_sub_distrib, sum_permFiber_doobM_succ]
      have hconst : ∑ τ ∈ permFiber r σ, doobM f q r τ =
          ((permFiber r σ).card : ℝ) * doobM f q r σ := by
        rw [Finset.sum_congr rfl fun τ hτ => doobM_eq_of_mem_permFiber f q r hτ,
          Finset.sum_const, nsmul_eq_mul]
      linarith
    rw [hdiff0, mul_zero]
  have hconst_s : ∀ σ : Equiv.Perm (Fin n), ∀ τ ∈ permFiber r σ,
      doobDiff f q s σ = doobDiff f q s τ := by
    intro σ τ hτ
    have h1 : τ ∈ permFiber (s + 1) σ := permFiber_mono hsr σ hτ
    have h0 : τ ∈ permFiber s σ := permFiber_mono (Nat.le_of_lt hsr) σ hτ
    unfold doobDiff
    rw [doobM_eq_of_mem_permFiber f q (s + 1) h1, doobM_eq_of_mem_permFiber f q s h0]
  have hdouble :
      ∑ σ : Equiv.Perm (Fin n), ∑ τ ∈ permFiber r σ, doobDiff f q s σ * doobDiff f q r τ =
      c * ∑ τ : Equiv.Perm (Fin n), doobDiff f q s τ * doobDiff f q r τ := by
    calc
      ∑ σ : Equiv.Perm (Fin n), ∑ τ ∈ permFiber r σ, doobDiff f q s σ * doobDiff f q r τ
          = ∑ σ : Equiv.Perm (Fin n), ∑ τ ∈ permFiber r σ,
              doobDiff f q s τ * doobDiff f q r τ :=
            Finset.sum_congr rfl fun σ _ =>
              Finset.sum_congr rfl fun τ hτ => by rw [hconst_s σ τ hτ]
      _ = ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
            if τ ∈ permFiber r σ then doobDiff f q s τ * doobDiff f q r τ else 0 := by
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [← Finset.sum_filter]
            simp
      _ = ∑ τ : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n),
            if σ ∈ permFiber r τ then doobDiff f q s τ * doobDiff f q r τ else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun τ _ =>
              Finset.sum_congr rfl fun σ _ => by simp [mem_permFiber_comm]
      _ = ∑ τ : Equiv.Perm (Fin n),
            ((permFiber r τ).card : ℝ) * (doobDiff f q s τ * doobDiff f q r τ) := by
            refine Finset.sum_congr rfl fun τ _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            congr 1
            simp
      _ = c * ∑ τ : Equiv.Perm (Fin n), doobDiff f q s τ * doobDiff f q r τ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun τ _ => by rw [hcard τ]
  have hmul0 : c * ∑ τ : Equiv.Perm (Fin n), doobDiff f q s τ * doobDiff f q r τ = 0 :=
    hdouble.symm.trans hzero
  exact (mul_eq_zero.mp hmul0).resolve_left hc_pos.ne'

/-- Transposition coupling bound: if `f` is `1`-exchange Lipschitz, then `|Delta_r(sigma)| <= 1`
for every `r < q <= n` and every permutation `sigma`. -/
lemma abs_doobDiff_le_one {n : ℕ} (f : Finset (Fin n) → ℝ)
    (hexch : ∀ U : Finset (Fin n), ∀ i j : Fin n, i ∉ U → j ∉ U →
      |f (insert i U) - f (insert j U)| ≤ 1)
    {q r : ℕ} (hrq : r < q) (hqn : q ≤ n) (σ : Equiv.Perm (Fin n)) :
    |doobDiff f q r σ| ≤ 1 := by
  have hrn : r < n := lt_of_lt_of_le hrq hqn
  -- First show `|M_{r+1}(sigma) - M_{r+1}(tau)| <= 1` for every `tau in permFiber r sigma`.
  have hpair : ∀ τ ∈ permFiber r σ, |doobM f q (r + 1) σ - doobM f q (r + 1) τ| ≤ 1 := by
    intro τ hτ
    have hτ_eq : ∀ k : Fin n, k.val < r → σ k = τ k := (Finset.mem_filter.mp hτ).2
    let a : Fin n := σ ⟨r, hrn⟩
    let b : Fin n := τ ⟨r, hrn⟩
    let sw : Equiv.Perm (Fin n) := Equiv.swap a b
    have hsw_fix : ∀ k : Fin n, k.val < r → sw (σ k) = σ k := by
      intro k hk
      have hne_a : σ k ≠ a := by
        intro heq
        have hkr := σ.injective heq
        have : k.val = r := congrArg Fin.val hkr
        omega
      have hne_b : σ k ≠ b := by
        intro heq
        rw [hτ_eq k hk] at heq
        have hkr := τ.injective heq
        have : k.val = r := congrArg Fin.val hkr
        omega
      exact Equiv.swap_apply_of_ne_of_ne hne_a hne_b
    have hmap : ∀ π ∈ permFiber (r + 1) σ, sw * π ∈ permFiber (r + 1) τ := by
      intro π hπ
      have hπ_eq : ∀ k : Fin n, k.val < r + 1 → σ k = π k := (Finset.mem_filter.mp hπ).2
      simp only [permFiber, Finset.mem_filter, Finset.mem_univ, true_and]
      intro k hk
      change τ k = sw (π k)
      rw [← hπ_eq k hk]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
      · rw [hsw_fix k hlt, hτ_eq k hlt]
      · have hk_eq : k = ⟨r, hrn⟩ := Fin.ext heq
        subst hk_eq
        exact (Equiv.swap_apply_left a b).symm
    have hbij : ∑ ρ ∈ permFiber (r + 1) τ, f (permPrefix q ρ) =
        ∑ π ∈ permFiber (r + 1) σ, f (permPrefix q (sw * π)) := by
      refine (Finset.sum_bij (fun π _ => sw * π) hmap ?_ ?_ ?_).symm
      · intro π₁ _ π₂ _ heq
        exact mul_left_cancel heq
      · intro ρ hρ
        refine ⟨sw * ρ, ?_, by simp [sw]⟩
        have hρ_eq : ∀ k : Fin n, k.val < r + 1 → τ k = ρ k := (Finset.mem_filter.mp hρ).2
        simp only [permFiber, Finset.mem_filter, Finset.mem_univ, true_and]
        intro k hk
        change σ k = sw (ρ k)
        rw [← hρ_eq k hk]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
        · rw [← hτ_eq k hlt, hsw_fix k hlt]
        · have hk_eq : k = ⟨r, hrn⟩ := Fin.ext heq
          subst hk_eq
          exact (Equiv.swap_apply_right a b).symm
      · intro π _
        rfl
    have hpt : ∀ π ∈ permFiber (r + 1) σ,
        |f (permPrefix q π) - f (permPrefix q (sw * π))| ≤ 1 := by
      intro π hπ
      have hπ_eq : ∀ k : Fin n, k.val < r + 1 → σ k = π k := (Finset.mem_filter.mp hπ).2
      have himg : permPrefix q (sw * π) = (permPrefix q π).image sw := by
        unfold permPrefix
        rw [Finset.image_image]
        rfl
      have ha_mem : a ∈ permPrefix q π := by
        unfold permPrefix
        refine Finset.mem_image.mpr ⟨⟨r, hrn⟩, ?_, ?_⟩
        · simp [hrq]
        · exact (hπ_eq ⟨r, hrn⟩ (Nat.lt_succ_self r)).symm
      by_cases hb_mem : b ∈ permPrefix q π
      · have hsame : (permPrefix q π).image sw = permPrefix q π := by
          ext x
          simp only [Finset.mem_image]
          constructor
          · rintro ⟨y, hy, rfl⟩
            by_cases hya : y = a
            · subst hya; simpa [sw] using hb_mem
            · by_cases hyb : y = b
              · subst hyb; simpa [sw] using ha_mem
              · rw [Equiv.swap_apply_of_ne_of_ne hya hyb]; exact hy
          · intro hx
            refine ⟨sw x, ?_, by simp [sw]⟩
            by_cases hxa : x = a
            · subst hxa; simpa [sw] using hb_mem
            · by_cases hxb : x = b
              · subst hxb; simpa [sw] using ha_mem
              · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]; exact hx
        rw [himg, hsame, sub_self, abs_zero]
        norm_num
      · let U := (permPrefix q π).erase a
        have haU : a ∉ U := Finset.notMem_erase a _
        have hbU : b ∉ U := fun h => hb_mem (Finset.mem_of_mem_erase h)
        have hpi : permPrefix q π = insert a U := (Finset.insert_erase ha_mem).symm
        have hswpi : permPrefix q (sw * π) = insert b U := by
          rw [himg, hpi, Finset.image_insert]
          have hswa : sw a = b := Equiv.swap_apply_left a b
          have hUfix : U.image sw = U := by
            ext x
            simp only [Finset.mem_image]
            constructor
            · rintro ⟨y, hy, rfl⟩
              have hya : y ≠ a := fun h => haU (h ▸ hy)
              have hyb : y ≠ b := fun h => hbU (h ▸ hy)
              rw [Equiv.swap_apply_of_ne_of_ne hya hyb]
              exact hy
            · intro hx
              have hxa : x ≠ a := fun h => haU (h ▸ hx)
              have hxb : x ≠ b := fun h => hbU (h ▸ hx)
              exact ⟨x, hx, Equiv.swap_apply_of_ne_of_ne hxa hxb⟩
          rw [hswa, hUfix]
        rw [hpi, hswpi]
        exact hexch U a b haU hbU
    unfold doobM
    have hcard_eq : ((permFiber (r + 1) τ).card : ℝ) = ((permFiber (r + 1) σ).card : ℝ) := by
      exact_mod_cast permFiber_card_eq (r + 1) τ σ
    have hc_pos : (0 : ℝ) < ((permFiber (r + 1) σ).card : ℝ) :=
      Nat.cast_pos.mpr (permFiber_card_pos (r + 1) σ)
    rw [hcard_eq, hbij, ← sub_div, ← Finset.sum_sub_distrib, abs_div,
      abs_of_pos hc_pos, div_le_one hc_pos]
    calc
      |∑ π ∈ permFiber (r + 1) σ, (f (permPrefix q π) - f (permPrefix q (sw * π)))|
          ≤ ∑ π ∈ permFiber (r + 1) σ, |f (permPrefix q π) - f (permPrefix q (sw * π))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _π ∈ permFiber (r + 1) σ, (1 : ℝ) := Finset.sum_le_sum hpt
      _ = ((permFiber (r + 1) σ).card : ℝ) := by simp
  -- Average `hpair` over `tau in permFiber r sigma` using the tower property:
  have hcard_pos : (0 : ℝ) < ((permFiber r σ).card : ℝ) :=
    Nat.cast_pos.mpr (permFiber_card_pos r σ)
  have hdiff_eq : ((permFiber r σ).card : ℝ) * doobDiff f q r σ =
      ∑ τ ∈ permFiber r σ, (doobM f q (r + 1) σ - doobM f q (r + 1) τ) := by
    unfold doobDiff
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sum_permFiber_doobM_succ]
    ring
  have habs : ((permFiber r σ).card : ℝ) * |doobDiff f q r σ| ≤ ((permFiber r σ).card : ℝ) := by
    calc
      ((permFiber r σ).card : ℝ) * |doobDiff f q r σ|
          = |((permFiber r σ).card : ℝ) * doobDiff f q r σ| := by
            rw [abs_mul, abs_of_pos hcard_pos]
      _ = |∑ τ ∈ permFiber r σ, (doobM f q (r + 1) σ - doobM f q (r + 1) τ)| := by
            rw [hdiff_eq]
      _ ≤ ∑ τ ∈ permFiber r σ, |doobM f q (r + 1) σ - doobM f q (r + 1) τ| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _τ ∈ permFiber r σ, (1 : ℝ) := Finset.sum_le_sum hpair
      _ = ((permFiber r σ).card : ℝ) := by simp
  nlinarith

/-- Exact telescoping + orthogonality variance bound `Var(f(permPrefix q)) <= q` (Lemma 2.3). -/
theorem perm_prefix_var_le {n : ℕ} (f : Finset (Fin n) → ℝ)
    (hexch : ∀ U : Finset (Fin n), ∀ i j : Fin n, i ∉ U → j ∉ U →
      |f (insert i U) - f (insert j U)| ≤ 1)
    {q : ℕ} (hqn : q ≤ n) :
    permVar (fun σ => f (permPrefix q σ)) ≤ (q : ℝ) := by
  have htele : ∀ σ : Equiv.Perm (Fin n),
      f (permPrefix q σ) - permMean (fun τ => f (permPrefix q τ)) =
      ∑ r ∈ Finset.range q, doobDiff f q r σ := by
    intro σ
    rw [← doobM_self f q σ, ← doobM_zero f q σ]
    exact (Finset.sum_range_sub (fun r => doobM f q r σ) q).symm
  have hsum_sq :
      ∑ σ : Equiv.Perm (Fin n),
        (f (permPrefix q σ) - permMean (fun τ => f (permPrefix q τ))) ^ 2 =
      ∑ r ∈ Finset.range q, ∑ σ : Equiv.Perm (Fin n), (doobDiff f q r σ) ^ 2 := by
    have hexpand : ∀ σ : Equiv.Perm (Fin n),
        (f (permPrefix q σ) - permMean (fun τ => f (permPrefix q τ))) ^ 2 =
        ∑ r ∈ Finset.range q, ∑ s ∈ Finset.range q,
          doobDiff f q r σ * doobDiff f q s σ := by
      intro σ
      rw [htele σ, sq, Finset.sum_mul_sum]
    calc
      ∑ σ : Equiv.Perm (Fin n),
          (f (permPrefix q σ) - permMean (fun τ => f (permPrefix q τ))) ^ 2
          = ∑ σ : Equiv.Perm (Fin n), ∑ r ∈ Finset.range q, ∑ s ∈ Finset.range q,
              doobDiff f q r σ * doobDiff f q s σ :=
            Finset.sum_congr rfl fun σ _ => hexpand σ
      _ = ∑ r ∈ Finset.range q, ∑ s ∈ Finset.range q, ∑ σ : Equiv.Perm (Fin n),
            doobDiff f q r σ * doobDiff f q s σ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
      _ = ∑ r ∈ Finset.range q, ∑ σ : Equiv.Perm (Fin n), (doobDiff f q r σ) ^ 2 := by
            refine Finset.sum_congr rfl fun r hr => ?_
            rw [Finset.sum_eq_single r]
            · refine Finset.sum_congr rfl fun σ _ => (sq _).symm
            · intro s _ hsr
              rcases lt_or_gt_of_ne hsr with hslt | hrlt
              · have h0 := doobDiff_orthog f q s r hslt
                calc
                  ∑ σ : Equiv.Perm (Fin n), doobDiff f q r σ * doobDiff f q s σ
                      = ∑ σ : Equiv.Perm (Fin n), doobDiff f q s σ * doobDiff f q r σ :=
                        Finset.sum_congr rfl fun σ _ => mul_comm _ _
                  _ = 0 := h0
              · exact doobDiff_orthog f q r s hrlt
            · intro hnot; exact absurd hr hnot
  unfold permVar
  unfold permMean at hsum_sq ⊢
  rw [hsum_sq]
  have hcard_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin n)) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_iff₀ hcard_pos]
  calc
    ∑ r ∈ Finset.range q, ∑ σ : Equiv.Perm (Fin n), (doobDiff f q r σ) ^ 2
        ≤ ∑ r ∈ Finset.range q, ∑ _σ : Equiv.Perm (Fin n), (1 : ℝ) := by
          refine Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun σ _ => ?_
          have h1 := abs_doobDiff_le_one f hexch (Finset.mem_range.mp hr) hqn σ
          have hsq : (doobDiff f q r σ) ^ 2 = |doobDiff f q r σ| ^ 2 := (sq_abs _).symm
          rw [hsq]
          nlinarith [abs_nonneg (doobDiff f q r σ)]
    _ = (q : ℝ) * (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
          simp

/-- Mean monotonicity of `permPrefix` for monotone set functions (Lemma 2.3). -/
theorem perm_prefix_mean_mono {n : ℕ} (f : Finset (Fin n) → ℝ)
    (hmono : ∀ U V : Finset (Fin n), U ⊆ V → f U ≤ f V)
    {q₁ q₂ : ℕ} (hq : q₁ ≤ q₂) :
    permMean (fun σ => f (permPrefix q₁ σ)) ≤ permMean (fun σ => f (permPrefix q₂ σ)) := by
  unfold permMean
  have hcard_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin n)) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  refine div_le_div_of_nonneg_right ?_ hcard_pos.le
  refine Finset.sum_le_sum fun σ _ => hmono _ _ ?_
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
  exact Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr
    ⟨Finset.mem_univ k, lt_of_lt_of_le (Finset.mem_filter.mp hk).2 hq⟩, rfl⟩

/-- Generalized Lemma 2.3 instantiated for commutative-monoid deficiency `monoidDeficiency w`. -/
theorem monoidDeficiency_var_le {M : Type*} [CommMonoid M] [DecidableEq M] {n : ℕ}
    (w : Fin n → M) {q : ℕ} (hqn : q ≤ n) :
    permVar (fun σ => monoidDeficiency w (permPrefix q σ)) ≤ (q : ℝ) :=
  perm_prefix_var_le (monoidDeficiency w) (fun U _ _ hi hj =>
    monoidDeficiency_exchange_lipschitz w U hi hj) hqn

theorem monoidDeficiency_mean_mono {M : Type*} [CommMonoid M] [DecidableEq M] {n : ℕ}
    (w : Fin n → M) {q₁ q₂ : ℕ} (hq : q₁ ≤ q₂) :
    permMean (fun σ => monoidDeficiency w (permPrefix q₁ σ)) ≤
      permMean (fun σ => monoidDeficiency w (permPrefix q₂ σ)) :=
  perm_prefix_mean_mono (monoidDeficiency w) (fun _ _ h => monoidDeficiency_mono w h) hq

/-! ### Part 3: Chebyshev Inequality & Unified Proposition 2.4 Dichotomy -/

/-- Finite Chebyshev lower-tail inequality on `Equiv.Perm (Fin n)`. -/
theorem perm_chebyshev_lower {n : ℕ} (X : Equiv.Perm (Fin n) → ℝ)
    {t : ℝ} (ht : t < permMean X) :
    ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) => X σ ≤ t).card : ℝ) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤
      permVar X / (permMean X - t) ^ 2 := by
  have hcard_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin n)) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hδ : 0 < permMean X - t := sub_pos.mpr ht
  have hδ2 : 0 < (permMean X - t) ^ 2 := sq_pos_of_pos hδ
  have hsum :
      ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) => X σ ≤ t).card : ℝ) *
        (permMean X - t) ^ 2 ≤
      ∑ σ : Equiv.Perm (Fin n), (X σ - permMean X) ^ 2 := by
    calc
      ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) => X σ ≤ t).card : ℝ) *
          (permMean X - t) ^ 2
          = ∑ _σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => X σ ≤ t),
              (permMean X - t) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => X σ ≤ t),
            (X σ - permMean X) ^ 2 := by
            refine Finset.sum_le_sum fun σ hσ => ?_
            have hle : X σ ≤ t := (Finset.mem_filter.mp hσ).2
            nlinarith
      _ ≤ ∑ σ : Equiv.Perm (Fin n), (X σ - permMean X) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun σ => sq_nonneg _
  unfold permVar
  change _ ≤ ((∑ σ : Equiv.Perm (Fin n), (X σ - permMean X) ^ 2) /
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) / (permMean X - t) ^ 2
  rw [div_div, div_le_div_iff₀ hcard_pos (mul_pos hcard_pos hδ2)]
  nlinarith

/-- Complement of `permPrefix (n / 2) sigma` has the exact same distribution as
`permPrefix (n - n / 2) sigma` (via reversing the permutation indices). -/
def revPerm {n : ℕ} : Equiv.Perm (Fin n) :=
  { toFun := fun k => ⟨n - 1 - k.val, by omega⟩
    invFun := fun k => ⟨n - 1 - k.val, by omega⟩
    left_inv := fun k => Fin.ext (by dsimp; omega)
    right_inv := fun k => Fin.ext (by dsimp; omega) }

lemma revPerm_mul_revPerm {n : ℕ} : (@revPerm n) * (@revPerm n) = 1 := by
  ext k
  change n - 1 - (n - 1 - k.val) = k.val
  have hk := k.isLt
  omega

lemma permPrefix_compl_eq {n : ℕ} (q : ℕ) (hq : q ≤ n) (σ : Equiv.Perm (Fin n)) :
    (permPrefix q σ)ᶜ = permPrefix (n - q) (σ * revPerm) := by
  ext x
  simp only [Finset.mem_compl, permPrefix, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · intro hx
    refine ⟨revPerm (σ⁻¹ x), ?_, ?_⟩
    · have hge : q ≤ (σ⁻¹ x).val := by
        by_contra hlt
        push Not at hlt
        exact hx ⟨σ⁻¹ x, hlt, σ.apply_symm_apply x⟩
      change n - 1 - (σ⁻¹ x).val < n - q
      have hlt := (σ⁻¹ x).isLt
      omega
    · change σ (revPerm (revPerm (σ⁻¹ x))) = x
      have hrr : revPerm (revPerm (σ⁻¹ x)) = σ⁻¹ x := by
        have := congrArg (fun p : Equiv.Perm (Fin n) => p (σ⁻¹ x)) (@revPerm_mul_revPerm n)
        simpa using this
      rw [hrr]
      exact σ.apply_symm_apply x
  · rintro ⟨k, hk, rfl⟩ ⟨j, hj, heq⟩
    have hkj : revPerm k = j := σ.injective heq.symm
    have hval : n - 1 - k.val = j.val := congrArg Fin.val hkj
    omega

/-- Unified Proposition 2.4 Dichotomy (holds simultaneously for additive Subset Sum AND
multiplicative Exact Subset Product!):
For any `d_thresh > d_cheb` and any `w : Fin n -> M`, EITHER
  (1) `E[d(V_{n/2})] <= d_thresh * n` (the low-deficiency regime for Theorem 5.1), OR
  (2) `E[d(V_{n/2})] > d_thresh * n`, in which case for a uniform permutation `sigma`,
      the balanced split `V = permPrefix (n/2) sigma`, `V^c` has BOTH supports bounded by
      `2^((1/2 - d_cheb)*n + 1/2)` with probability at least
      `1 - 2 / ((d_thresh - d_cheb)^2 * n)`! -/
theorem prelim_search_dichotomy {M : Type*} [CommMonoid M] [DecidableEq M] {n : ℕ}
    (hn : 1 ≤ n) (w : Fin n → M) {d_thresh d_cheb : ℝ} (hd : d_cheb < d_thresh) :
    permMean (fun σ => monoidDeficiency w (permPrefix (n / 2) σ)) ≤ d_thresh * (n : ℝ) ∨
    (1 - 2 / ((d_thresh - d_cheb) ^ 2 * (n : ℝ)) ≤
      ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
        ((monoidSupport w (permPrefix (n / 2) σ)).card : ℝ) ≤
          (2 : ℝ) ^ (((1 : ℝ) / 2 - d_cheb) * (n : ℝ) + (1 : ℝ) / 2) ∧
        ((monoidSupport w (permPrefix (n / 2) σ)ᶜ).card : ℝ) ≤
          (2 : ℝ) ^ (((1 : ℝ) / 2 - d_cheb) * (n : ℝ) + (1 : ℝ) / 2)).card : ℝ) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) := by
  by_cases hlow :
      permMean (fun σ => monoidDeficiency w (permPrefix (n / 2) σ)) ≤ d_thresh * (n : ℝ)
  · exact Or.inl hlow
  · right
    push Not at hlow
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hq1 : n / 2 ≤ n := Nat.div_le_self n 2
    have hq2 : n - n / 2 ≤ n := Nat.sub_le n (n / 2)
    have hq12 : n / 2 ≤ n - n / 2 := by omega
    have hlow2 : d_thresh * (n : ℝ) <
        permMean (fun σ => monoidDeficiency w (permPrefix (n - n / 2) σ)) :=
      lt_of_lt_of_le hlow (monoidDeficiency_mean_mono w hq12)
    have hδ : 0 < (d_thresh - d_cheb) * (n : ℝ) := mul_pos (sub_pos.mpr hd) hn_pos
    have hgap1 : (d_thresh - d_cheb) * (n : ℝ) ≤
        permMean (fun σ => monoidDeficiency w (permPrefix (n / 2) σ)) - d_cheb * (n : ℝ) := by
      linarith
    have hgap2 : (d_thresh - d_cheb) * (n : ℝ) ≤
        permMean (fun σ => monoidDeficiency w (permPrefix (n - n / 2) σ)) - d_cheb * (n : ℝ) := by
      linarith
    have hcheb1 := perm_chebyshev_lower (fun σ => monoidDeficiency w (permPrefix (n / 2) σ))
      (t := d_cheb * (n : ℝ)) (by linarith)
    have hcheb2 := perm_chebyshev_lower (fun σ => monoidDeficiency w (permPrefix (n - n / 2) σ))
      (t := d_cheb * (n : ℝ)) (by linarith)
    have hvar1 : permVar (fun σ => monoidDeficiency w (permPrefix (n / 2) σ)) ≤ (n : ℝ) :=
      (monoidDeficiency_var_le w hq1).trans (by exact_mod_cast hq1)
    have hvar2 : permVar (fun σ => monoidDeficiency w (permPrefix (n - n / 2) σ)) ≤ (n : ℝ) :=
      (monoidDeficiency_var_le w hq2).trans (by exact_mod_cast hq2)
    have htail1 :
        ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
            monoidDeficiency w (permPrefix (n / 2) σ) ≤ d_cheb * (n : ℝ)).card : ℝ) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤
        1 / ((d_thresh - d_cheb) ^ 2 * (n : ℝ)) := by
      calc
        _ ≤ permVar (fun σ => monoidDeficiency w (permPrefix (n / 2) σ)) /
              (permMean (fun σ => monoidDeficiency w (permPrefix (n / 2) σ)) -
                d_cheb * (n : ℝ)) ^ 2 := hcheb1
        _ ≤ (n : ℝ) / ((d_thresh - d_cheb) * (n : ℝ)) ^ 2 := by
              have hvar_nn : 0 ≤ permVar (fun σ => monoidDeficiency w (permPrefix (n / 2) σ)) := by
                unfold permVar permMean
                exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
                  (Nat.cast_nonneg _)
              exact div_le_div₀ (by positivity) hvar1 (sq_pos_of_pos hδ)
                (sq_le_sq' (by linarith) hgap1)
        _ = 1 / ((d_thresh - d_cheb) ^ 2 * (n : ℝ)) := by
              field_simp [hn_pos.ne', (sub_pos.mpr hd).ne']
    have htail2 :
        ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
            monoidDeficiency w (permPrefix (n - n / 2) σ) ≤ d_cheb * (n : ℝ)).card : ℝ) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤
        1 / ((d_thresh - d_cheb) ^ 2 * (n : ℝ)) := by
      calc
        _ ≤ permVar (fun σ => monoidDeficiency w (permPrefix (n - n / 2) σ)) /
              (permMean (fun σ => monoidDeficiency w (permPrefix (n - n / 2) σ)) -
                d_cheb * (n : ℝ)) ^ 2 := hcheb2
        _ ≤ (n : ℝ) / ((d_thresh - d_cheb) * (n : ℝ)) ^ 2 := by
              exact div_le_div₀ (by positivity) hvar2 (sq_pos_of_pos hδ)
                (sq_le_sq' (by linarith) hgap2)
        _ = 1 / ((d_thresh - d_cheb) ^ 2 * (n : ℝ)) := by
              field_simp [hn_pos.ne', (sub_pos.mpr hd).ne']
    -- Identify the complement tail card with `htail2` via right multiplication by `revPerm`:
    have hcompl_card :
        (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
          monoidDeficiency w (permPrefix (n / 2) σ)ᶜ ≤ d_cheb * (n : ℝ)).card =
        (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
          monoidDeficiency w (permPrefix (n - n / 2) σ) ≤ d_cheb * (n : ℝ)).card := by
      refine Finset.card_bij (fun σ _ => σ * revPerm) ?_ ?_ ?_
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        rwa [permPrefix_compl_eq (n / 2) hq1 σ] at hσ
      · intro σ₁ _ σ₂ _ heq
        exact mul_right_cancel heq
      · intro τ hτ
        refine ⟨τ * revPerm, ?_, by rw [mul_assoc, revPerm_mul_revPerm, mul_one]⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
        rw [permPrefix_compl_eq (n / 2) hq1 (τ * revPerm), mul_assoc, revPerm_mul_revPerm, mul_one]
        exact hτ
    -- On the good event (neither tail holds), both supports fit under the cap:
    set Good := Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
      ((monoidSupport w (permPrefix (n / 2) σ)).card : ℝ) ≤
        (2 : ℝ) ^ (((1 : ℝ) / 2 - d_cheb) * (n : ℝ) + (1 : ℝ) / 2) ∧
      ((monoidSupport w (permPrefix (n / 2) σ)ᶜ).card : ℝ) ≤
        (2 : ℝ) ^ (((1 : ℝ) / 2 - d_cheb) * (n : ℝ) + (1 : ℝ) / 2)
    set Bad1 := Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
      monoidDeficiency w (permPrefix (n / 2) σ) ≤ d_cheb * (n : ℝ)
    set Bad2 := Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
      monoidDeficiency w (permPrefix (n / 2) σ)ᶜ ≤ d_cheb * (n : ℝ)
    have hcover : (Finset.univ : Finset (Equiv.Perm (Fin n))) ⊆ Good ∪ (Bad1 ∪ Bad2) := by
      intro σ _
      by_cases h1 : monoidDeficiency w (permPrefix (n / 2) σ) ≤ d_cheb * (n : ℝ)
      · exact Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩))
      · by_cases h2 : monoidDeficiency w (permPrefix (n / 2) σ)ᶜ ≤ d_cheb * (n : ℝ)
        · exact Finset.mem_union_right _
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩))
        · push Not at h1 h2
          refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩)
          · rw [monoidSupport_card_eq_two_rpow, card_permPrefix hq1]
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            have hhalf : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
              have : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
              have hR : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
              linarith
            linarith
          · rw [monoidSupport_card_eq_two_rpow, permPrefix_compl_eq (n / 2) hq1 σ,
              card_permPrefix hq2, ← permPrefix_compl_eq (n / 2) hq1 σ]
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            have hceil : ((n - n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 + 1 / 2 := by
              have : 2 * (n - n / 2) ≤ n + 1 := by omega
              have hR : (2 : ℝ) * ((n - n / 2 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast this
              linarith
            linarith
    have hcard_tot : Fintype.card (Equiv.Perm (Fin n)) ≤ Good.card + Bad1.card + Bad2.card := by
      calc
        Fintype.card (Equiv.Perm (Fin n)) = (Finset.univ : Finset (Equiv.Perm (Fin n))).card :=
          Finset.card_univ.symm
        _ ≤ (Good ∪ (Bad1 ∪ Bad2)).card := Finset.card_le_card hcover
        _ ≤ Good.card + (Bad1 ∪ Bad2).card := Finset.card_union_le _ _
        _ ≤ Good.card + (Bad1.card + Bad2.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
        _ = Good.card + Bad1.card + Bad2.card := by omega
    have hcard_totR : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤
        (Good.card : ℝ) + (Bad1.card : ℝ) + (Bad2.card : ℝ) := by
      exact_mod_cast hcard_tot
    have hN_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin n)) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hBad2 : (Bad2.card : ℝ) / (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤
        1 / ((d_thresh - d_cheb) ^ 2 * (n : ℝ)) := by
      rw [show (Bad2.card : ℝ) = ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
          monoidDeficiency w (permPrefix (n - n / 2) σ) ≤ d_cheb * (n : ℝ)).card : ℝ) by
        exact_mod_cast hcompl_card]
      exact htail2
    have hdiv : (1 : ℝ) ≤
        (Good.card : ℝ) / (Fintype.card (Equiv.Perm (Fin n)) : ℝ) +
        (Bad1.card : ℝ) / (Fintype.card (Equiv.Perm (Fin n)) : ℝ) +
        (Bad2.card : ℝ) / (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
      rw [← add_div, ← add_div, one_le_div hN_pos]
      exact hcard_totR
    have h2 : 1 / ((d_thresh - d_cheb) ^ 2 * (n : ℝ)) +
        1 / ((d_thresh - d_cheb) ^ 2 * (n : ℝ)) =
        2 / ((d_thresh - d_cheb) ^ 2 * (n : ℝ)) := by ring
    linarith

/-! ### Part 4: Concrete Instantiations for Subset Sum `(Int, +)` and Subset Product `(Nat, *)` -/

/-- Additive subset-sum support `Sigma_+(V) = {sum_{i in I} c_i : I subseteq V}` over `Int`. -/
def additiveSupport {n : ℕ} (c : Fin n → ℤ) (V : Finset (Fin n)) : Finset ℤ :=
  V.powerset.image (fun I => ∑ i ∈ I, c i)

lemma additiveSupport_def {n : ℕ} (c : Fin n → ℤ) (V : Finset (Fin n)) :
    additiveSupport c V = V.powerset.image (fun I => ∑ i ∈ I, c i) := by rfl

/-- Additive deficiency `d_+(V) = |V| - log_2 |Sigma_+(V)|`. -/
noncomputable def additiveDeficiency {n : ℕ} (c : Fin n → ℤ) (V : Finset (Fin n)) : ℝ :=
  (V.card : ℝ) - Real.logb 2 ((additiveSupport c V).card : ℝ)

lemma additiveDeficiency_def {n : ℕ} (c : Fin n → ℤ) (V : Finset (Fin n)) :
    additiveDeficiency c V = (V.card : ℝ) - Real.logb 2 ((additiveSupport c V).card : ℝ) := by rfl

lemma additiveSupport_card_eq_monoid {n : ℕ} (c : Fin n → ℤ) (V : Finset (Fin n)) :
    (additiveSupport c V).card =
      (monoidSupport (fun i => Multiplicative.ofAdd (c i)) V).card := by
  unfold additiveSupport monoidSupport
  have h : (V.powerset.image fun I => ∏ i ∈ I, Multiplicative.ofAdd (c i)) =
      (V.powerset.image fun I => ∑ i ∈ I, c i).image Multiplicative.ofAdd := by
    rw [Finset.image_image]
    refine Finset.image_congr fun I _ => ?_
    exact (ofAdd_sum I c).symm
  rw [h, Finset.card_image_of_injective _ Multiplicative.ofAdd.injective]

lemma additiveDeficiency_eq_monoid {n : ℕ} (c : Fin n → ℤ) (V : Finset (Fin n)) :
    additiveDeficiency c V = monoidDeficiency (fun i => Multiplicative.ofAdd (c i)) V := by
  unfold additiveDeficiency monoidDeficiency
  rw [additiveSupport_card_eq_monoid]

/-- Multiplicative subset-product support `Sigma_*(V) = {prod_{i in I} a_i : I subseteq V}`
over `Nat`. -/
abbrev multiplicativeSupport {n : ℕ} (a : Fin n → ℕ) (V : Finset (Fin n)) : Finset ℕ :=
  monoidSupport a V

/-- Multiplicative deficiency `d_*(V) = |V| - log_2 |Sigma_*(V)|`. -/
noncomputable abbrev multiplicativeDeficiency {n : ℕ} (a : Fin n → ℕ)
    (V : Finset (Fin n)) : ℝ :=
  monoidDeficiency a V

/-- Additive Subset Sum Proposition 2.4 dichotomy (immediate instantiation). -/
theorem subsetSum_prelim_dichotomy {n : ℕ} (hn : 1 ≤ n) (c : Fin n → ℤ)
    {d_thresh d_cheb : ℝ} (hd : d_cheb < d_thresh) :
    permMean (fun σ => additiveDeficiency c (permPrefix (n / 2) σ)) ≤ d_thresh * (n : ℝ) ∨
    (1 - 2 / ((d_thresh - d_cheb) ^ 2 * (n : ℝ)) ≤
      ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
        ((additiveSupport c (permPrefix (n / 2) σ)).card : ℝ) ≤
          (2 : ℝ) ^ (((1 : ℝ) / 2 - d_cheb) * (n : ℝ) + (1 : ℝ) / 2) ∧
        ((additiveSupport c (permPrefix (n / 2) σ)ᶜ).card : ℝ) ≤
          (2 : ℝ) ^ (((1 : ℝ) / 2 - d_cheb) * (n : ℝ) + (1 : ℝ) / 2)).card : ℝ) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) := by
  simpa only [additiveDeficiency_eq_monoid, additiveSupport_card_eq_monoid] using
    prelim_search_dichotomy hn (fun i => Multiplicative.ofAdd (c i)) hd

/-- Multiplicative Exact Subset Product Proposition 2.4 dichotomy (immediate instantiation). -/
theorem subsetProduct_prelim_dichotomy {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℕ)
    {d_thresh d_cheb : ℝ} (hd : d_cheb < d_thresh) :
    permMean (fun σ => multiplicativeDeficiency a (permPrefix (n / 2) σ)) ≤ d_thresh * (n : ℝ) ∨
    (1 - 2 / ((d_thresh - d_cheb) ^ 2 * (n : ℝ)) ≤
      ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
        ((multiplicativeSupport a (permPrefix (n / 2) σ)).card : ℝ) ≤
          (2 : ℝ) ^ (((1 : ℝ) / 2 - d_cheb) * (n : ℝ) + (1 : ℝ) / 2) ∧
        ((multiplicativeSupport a (permPrefix (n / 2) σ)ᶜ).card : ℝ) ≤
          (2 : ℝ) ^ (((1 : ℝ) / 2 - d_cheb) * (n : ℝ) + (1 : ℝ) / 2)).card : ℝ) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) :=
  prelim_search_dichotomy hn a hd

end Papers.subset_sum_product_0488
