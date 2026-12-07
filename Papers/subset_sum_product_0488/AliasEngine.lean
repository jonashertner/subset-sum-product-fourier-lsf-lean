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
public import Papers.subset_sum_product_0488.AliasExtraction
public import Papers.subset_sum_product_0488.BoxcarBlocks
public import Papers.subset_sum_product_0488.BoxcarCertificate
public import Papers.subset_sum_product_0488.Deficiency
public import Papers.subset_sum_product_0488.FiniteProbSpace

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Phase 4B: Generic Biased 2-Level MitM Alias-Extraction Engine

Implements the concrete single-target Phase 4 alias-extraction trial on the finite product coin
space `AliasTrialCoin n` and `T`-trial space `AliasCoins n`:
1. Flipped modular sums (`modValF`, `tgtModF`) and affine-involution support preservation
   (`card_image_modValF_ge`).
2. Concrete 2-level MitM candidate lists (`aliasCandL`, `aliasCandR`), filtered lists
   (`aliasListL`, `aliasListR`), nonzero-discrepancy matched pairs (`aliasMatchPairs`),
   emitted aliases (`aliasTrialOut`), and honest raw work counter (`aliasTrialRawWork`).
3. Exact `rIdx`-averaged list size and matched-pair bounds.
4. Single-trial extraction probability lower bound (`single_trial_extract_prob_ge`) via exact
   pigeonhole over `k : Fin (aliasS0 n + 1)`, `S_n` symmetry, K-block deficiency Markov, and
   Paley-Zygmund prime bucketing, plus the `T`-trial miss bound (`multi_trial_miss_prob_le`).
-/

public section

namespace Papers.subset_sum_product_0488

open scoped BigOperators

/-! ### Part 1: Flipped Modular Sums & Support Cardinality Preservation -/

/-- Flipped modular weight sum on a subset `X` relative to flip set `F`:
`modValF w_mod F X = sum_{i in X \ F} w_mod i - sum_{i in X ∩ F} w_mod i`. -/
def modValF {M_G n : ℕ} (w_mod : Fin n → ZMod M_G)
    (F X : Finset (Fin n)) : ZMod M_G :=
  (∑ i ∈ X \ F, w_mod i) - ∑ i ∈ X ∩ F, w_mod i

/-- Flipped modular target `tgtModF w_mod tgt_mod F = tgt_mod - sum_{i in F} w_mod i`. -/
def tgtModF {M_G n : ℕ} (w_mod : Fin n → ZMod M_G)
    (tgt_mod : ZMod M_G) (F : Finset (Fin n)) : ZMod M_G :=
  tgt_mod - ∑ i ∈ F, w_mod i

lemma modValF_def {M_G n : ℕ} (w_mod : Fin n → ZMod M_G)
    (F X : Finset (Fin n)) :
    modValF w_mod F X = (∑ i ∈ X \ F, w_mod i) - ∑ i ∈ X ∩ F, w_mod i := by rfl

lemma tgtModF_def {M_G n : ℕ} (w_mod : Fin n → ZMod M_G)
    (tgt_mod : ZMod M_G) (F : Finset (Fin n)) :
    tgtModF w_mod tgt_mod F = tgt_mod - ∑ i ∈ F, w_mod i := by rfl

lemma modValF_eq_sum_ite {M_G n : ℕ} (w_mod : Fin n → ZMod M_G)
    (F X : Finset (Fin n)) :
    modValF w_mod F X = ∑ i ∈ X, if i ∈ F then -w_mod i else w_mod i := by
  classical
  unfold modValF
  have hpart : X = (X \ F) ∪ (X ∩ F) := (Finset.sdiff_union_inter X F).symm
  have hdisj : Disjoint (X \ F) (X ∩ F) := Finset.disjoint_sdiff_inter X F
  conv_rhs => rw [hpart, Finset.sum_union hdisj]
  have h1 : ∑ i ∈ X \ F, (if i ∈ F then -w_mod i else w_mod i) = ∑ i ∈ X \ F, w_mod i :=
    Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_sdiff.mp hi).2]
  have h2 : ∑ i ∈ X ∩ F, (if i ∈ F then -w_mod i else w_mod i) = -∑ i ∈ X ∩ F, w_mod i := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_inter.mp hi).2]
  rw [h1, h2, sub_eq_add_neg]

lemma modValF_union_disjoint {M_G n : ℕ} (w_mod : Fin n → ZMod M_G)
    (F : Finset (Fin n)) {X Y : Finset (Fin n)} (hXY : Disjoint X Y) :
    modValF w_mod F (X ∪ Y) = modValF w_mod F X + modValF w_mod F Y := by
  rw [modValF_eq_sum_ite, modValF_eq_sum_ite, modValF_eq_sum_ite, Finset.sum_union hXY]

lemma modValF_add_sum_F {M_G n : ℕ} (w_mod : Fin n → ZMod M_G)
    (F J : Finset (Fin n)) :
    modValF w_mod F J + ∑ i ∈ F, w_mod i = ∑ i ∈ symmDiff J F, w_mod i := by
  classical
  unfold modValF
  have hF : ∑ i ∈ F, w_mod i = (∑ i ∈ F \ J, w_mod i) + ∑ i ∈ J ∩ F, w_mod i := by
    have hdisj : Disjoint (F \ J) (J ∩ F) := Finset.disjoint_left.mpr fun i h1 h2 =>
      (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
    rw [← Finset.sum_union hdisj]
    congr 1; ext i; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hsd : ∑ i ∈ symmDiff J F, w_mod i = (∑ i ∈ J \ F, w_mod i) + ∑ i ∈ F \ J, w_mod i := by
    have hdisj : Disjoint (J \ F) (F \ J) := Finset.disjoint_left.mpr fun i h1 h2 =>
      (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
    rw [Finset.symmDiff_def, Finset.sum_union hdisj]
  rw [hF, hsd]; ring

lemma modValF_eq_tgtModF_iff {M_G n : ℕ} (w_mod : Fin n → ZMod M_G)
    (tgt_mod : ZMod M_G) (F J : Finset (Fin n)) :
    modValF w_mod F J = tgtModF w_mod tgt_mod F ↔ ∑ i ∈ symmDiff J F, w_mod i = tgt_mod := by
  rw [tgtModF_def, ← modValF_add_sum_F w_mod F J]
  constructor
  · intro h; rw [h]; ring
  · intro h; rw [← h]; ring

lemma modValF_symmDiff_sub {M_G n : ℕ} (w_mod : Fin n → ZMod M_G)
    (F S : Finset (Fin n)) {X : Finset (Fin n)} (hXS : X ⊆ S) :
    modValF w_mod F X + ∑ i ∈ S ∩ F, w_mod i = ∑ i ∈ symmDiff X (S ∩ F), w_mod i := by
  have h1 : modValF w_mod F X = modValF w_mod (S ∩ F) X := by
    rw [modValF_eq_sum_ite, modValF_eq_sum_ite]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiS : i ∈ S := hXS hi
    by_cases hiF : i ∈ F <;> simp [hiS, hiF]
  rw [h1, modValF_add_sum_F]

/-- Under `GoodMod` (no modular collisions between distinct exact monoid products on `S.powerset`),
`modValF w_mod F` on `S.powerset` takes at least `|(monoidSupport w_exact S)|` distinct values
in `ZMod M_G`. -/
theorem card_image_modValF_ge {M : Type*} [CommMonoid M] [DecidableEq M]
    {M_G n : ℕ} (w_exact : Fin n → M) (w_mod : Fin n → ZMod M_G)
    (F S : Finset (Fin n))
    (hGoodMod : ∀ Y₁ ⊆ S, ∀ Y₂ ⊆ S,
      (∑ i ∈ Y₁, w_mod i = ∑ i ∈ Y₂, w_mod i) → ∏ i ∈ Y₁, w_exact i = ∏ i ∈ Y₂, w_exact i) :
    (monoidSupport w_exact S).card ≤ (S.powerset.image fun X => modValF w_mod F X).card := by
  classical
  have himg_eq : (S.powerset.image fun X => modValF w_mod F X).card =
      (S.powerset.image fun Y => ∑ i ∈ Y, w_mod i).card := by
    let shift : ZMod M_G → ZMod M_G := fun v => v + ∑ i ∈ S ∩ F, w_mod i
    have hshift_inj : Function.Injective shift := fun a b h => add_right_cancel h
    rw [← Finset.card_image_of_injective _ hshift_inj, Finset.image_image]
    congr 1
    ext v
    simp only [Finset.mem_image, Finset.mem_powerset, Function.comp_apply, shift]
    constructor
    · rintro ⟨X, hXS, rfl⟩
      refine ⟨symmDiff X (S ∩ F), ?_, (modValF_symmDiff_sub w_mod F S hXS).symm⟩
      intro i hi
      rcases Finset.mem_symmDiff.mp hi with ⟨hiX, _⟩ | ⟨hiSF, _⟩
      · exact hXS hiX
      · exact (Finset.mem_inter.mp hiSF).1
    · rintro ⟨Y, hYS, rfl⟩
      have hX_sub : symmDiff Y (S ∩ F) ⊆ S := by
        intro i hi
        rcases Finset.mem_symmDiff.mp hi with ⟨hiY, _⟩ | ⟨hiSF, _⟩
        · exact hYS hiY
        · exact (Finset.mem_inter.mp hiSF).1
      refine ⟨symmDiff Y (S ∩ F), hX_sub, ?_⟩
      rw [modValF_symmDiff_sub w_mod F S hX_sub, symmDiff_symmDiff_cancel_right]
  rw [himg_eq]
  -- Map `S.powerset.image (sum w_mod)` surjectively onto `monoidSupport w_exact S` via choice:
  have hsurj : ∀ m ∈ monoidSupport w_exact S,
      ∃ v ∈ S.powerset.image (fun Y => ∑ i ∈ Y, w_mod i),
        ∀ Y ∈ S.powerset, ∑ i ∈ Y, w_mod i = v → ∏ i ∈ Y, w_exact i = m := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨Y₀, hY₀, rfl⟩
    refine ⟨∑ i ∈ Y₀, w_mod i, Finset.mem_image.mpr ⟨Y₀, hY₀, rfl⟩, fun Y hY heq => ?_⟩
    exact hGoodMod Y (Finset.mem_powerset.mp hY) Y₀ (Finset.mem_powerset.mp hY₀) heq
  let pick : ZMod M_G → Finset (Fin n) := fun v =>
    if h : ∃ Y ∈ S.powerset, ∑ i ∈ Y, w_mod i = v then h.choose else ∅
  have hsub : monoidSupport w_exact S ⊆
      (S.powerset.image fun Y => ∑ i ∈ Y, w_mod i).image (fun v => ∏ i ∈ pick v, w_exact i) := by
    intro m hm
    rcases hsurj m hm with ⟨v, hv, huniq⟩
    refine Finset.mem_image.mpr ⟨v, hv, ?_⟩
    rcases Finset.mem_image.mp hv with ⟨Y₀, hY₀, rfl⟩
    have hex : ∃ Y ∈ S.powerset, ∑ i ∈ Y, w_mod i = ∑ i ∈ Y₀, w_mod i := ⟨Y₀, hY₀, rfl⟩
    have hpick : pick (∑ i ∈ Y₀, w_mod i) = hex.choose := by
      dsimp only [pick]
      split_ifs
      rfl
    rw [hpick]
    exact huniq hex.choose hex.choose_spec.1 hex.choose_spec.2
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-! ### Part 2: Concrete Single-Target 2-Level MitM Filter Lists & Raw Work Counter -/

/-- Left candidate domain for intersection weight `k : Fin (aliasS0 n + 1)`. -/
noncomputable def aliasDomainL (n : ℕ) (σ : Equiv.Perm (Fin n))
    (k : Fin (aliasS0 n + 1)) : Finset (Finset (Fin n)) :=
  ((aliasRL n σ k.val).powerset ×ˢ (aliasMBlk n σ).powersetCard k.val).image fun p => p.1 ∪ p.2

/-- Right candidate domain for intersection weight `s0 - k`. -/
noncomputable def aliasDomainR (n : ℕ) (σ : Equiv.Perm (Fin n))
    (k : Fin (aliasS0 n + 1)) : Finset (Finset (Fin n)) :=
  ((aliasRR n σ k.val).powerset ×ˢ (aliasMBlk n σ).powersetCard (aliasS0 n - k.val)).image
    fun p => p.1 ∪ p.2

lemma card_aliasDomainL (n : ℕ) (σ : Equiv.Perm (Fin n)) (k : Fin (aliasS0 n + 1)) :
    (aliasDomainL n σ k).card = 2 ^ aliasSplitNL n k.val * Nat.choose (aliasM n) k.val := by
  classical
  have hdisj := (alias_blocks_disjoint_union σ k.val).1
  have hcards := alias_block_cards n σ k.val
  unfold aliasDomainL
  rw [Finset.card_image_of_injOn]
  · rw [Finset.card_product, Finset.card_powerset, Finset.card_powersetCard, hcards.1, hcards.2.1]
  · intro p₁ hp₁ p₂ hp₂ heq
    rcases Finset.mem_product.mp (Finset.mem_coe.mp hp₁) with ⟨hL1, hM1⟩
    rcases Finset.mem_product.mp (Finset.mem_coe.mp hp₂) with ⟨hL2, hM2⟩
    have hL1' := Finset.mem_powerset.mp hL1
    have hL2' := Finset.mem_powerset.mp hL2
    have hM1' := (Finset.mem_powersetCard.mp hM1).1
    have hM2' := (Finset.mem_powersetCard.mp hM2).1
    have h1 : p₁.1 = p₂.1 := by
      ext x
      have hx := Finset.ext_iff.mp heq x
      simp only [Finset.mem_union] at hx
      constructor
      · intro hx1
        rcases hx.mp (Or.inl hx1) with h | h
        · exact h
        · exact absurd (hM2' h) (Finset.disjoint_right.mp hdisj (hL1' hx1))
      · intro hx2
        rcases hx.mpr (Or.inl hx2) with h | h
        · exact h
        · exact absurd (hM1' h) (Finset.disjoint_right.mp hdisj (hL2' hx2))
    have h2 : p₁.2 = p₂.2 := by
      ext x
      have hx := Finset.ext_iff.mp heq x
      simp only [Finset.mem_union] at hx
      constructor
      · intro hx1
        rcases hx.mp (Or.inr hx1) with h | h
        · exact absurd (hL2' h) (Finset.disjoint_left.mp hdisj (hM1' hx1))
        · exact h
      · intro hx2
        rcases hx.mpr (Or.inr hx2) with h | h
        · exact absurd (hL1' h) (Finset.disjoint_left.mp hdisj (hM2' hx2))
        · exact h
    exact Prod.ext h1 h2

lemma card_aliasDomainR (n : ℕ) (σ : Equiv.Perm (Fin n)) (k : Fin (aliasS0 n + 1)) :
    (aliasDomainR n σ k).card =
      2 ^ ((n - aliasM n) - aliasSplitNL n k.val) *
        Nat.choose (aliasM n) (aliasS0 n - k.val) := by
  classical
  have hdisj := (alias_blocks_disjoint_union σ k.val).2.1
  have hcards := alias_block_cards n σ k.val
  unfold aliasDomainR
  rw [Finset.card_image_of_injOn]
  · rw [Finset.card_product, Finset.card_powerset, Finset.card_powersetCard, hcards.1,
      hcards.2.2.1]
  · intro p₁ hp₁ p₂ hp₂ heq
    rcases Finset.mem_product.mp (Finset.mem_coe.mp hp₁) with ⟨hR1, hM1⟩
    rcases Finset.mem_product.mp (Finset.mem_coe.mp hp₂) with ⟨hR2, hM2⟩
    have hR1' := Finset.mem_powerset.mp hR1
    have hR2' := Finset.mem_powerset.mp hR2
    have hM1' := (Finset.mem_powersetCard.mp hM1).1
    have hM2' := (Finset.mem_powersetCard.mp hM2).1
    have h1 : p₁.1 = p₂.1 := by
      ext x
      have hx := Finset.ext_iff.mp heq x
      simp only [Finset.mem_union] at hx
      constructor
      · intro hx1
        rcases hx.mp (Or.inl hx1) with h | h
        · exact h
        · exact absurd (hM2' h) (Finset.disjoint_right.mp hdisj (hR1' hx1))
      · intro hx2
        rcases hx.mpr (Or.inl hx2) with h | h
        · exact h
        · exact absurd (hM1' h) (Finset.disjoint_right.mp hdisj (hR2' hx2))
    have h2 : p₁.2 = p₂.2 := by
      ext x
      have hx := Finset.ext_iff.mp heq x
      simp only [Finset.mem_union] at hx
      constructor
      · intro hx1
        rcases hx.mp (Or.inr hx1) with h | h
        · exact absurd (hR2' h) (Finset.disjoint_left.mp hdisj (hM1' hx1))
        · exact h
      · intro hx2
        rcases hx.mpr (Or.inr hx2) with h | h
        · exact absurd (hR1' h) (Finset.disjoint_left.mp hdisj (hM2' hx2))
        · exact h
    exact Prod.ext h1 h2

/-- Filtered left list `List_L` for trial coin `tc = (σ, f, q, rIdx)` and weight `k`. -/
noncomputable def aliasListL {M_G n : ℕ} (w_mod : Fin n → ZMod M_G)
    (tc : AliasTrialCoin n) (k : Fin (aliasS0 n + 1)) : Finset (Finset (Fin n)) :=
  let F := aliasFlipSet tc.2.1
  let Q_t := tc.2.2.1.1
  let r_t := tc.2.2.2.val % Q_t
  (aliasDomainL n tc.1 k).filter fun X => (modValF w_mod F X).val % Q_t = r_t

/-- Filtered right list `List_R(carry)` for outer carry `carry : Bool`. -/
noncomputable def aliasListR {M_G n : ℕ} (w_mod : Fin n → ZMod M_G)
    (tgt_mod : ZMod M_G) (tc : AliasTrialCoin n) (k : Fin (aliasS0 n + 1))
    (carry : Bool) : Finset (Finset (Fin n)) :=
  let F := aliasFlipSet tc.2.1
  let Q_t := tc.2.2.1.1
  let r_t := tc.2.2.2.val % Q_t
  let tgtV := (tgtModF w_mod tgt_mod F).val + if carry then M_G else 0
  (aliasDomainR n tc.1 k).filter fun Y => ((modValF w_mod F Y).val + r_t) % Q_t = tgtV % Q_t

/-- Inner 2-level MitM candidate list for `aliasListL` with inner carry `cL : Bool`. -/
noncomputable def aliasCandL {M_G n : ℕ} (w_mod : Fin n → ZMod M_G)
    (tc : AliasTrialCoin n) (k : Fin (aliasS0 n + 1)) (cL : Bool) : Finset (Finset (Fin n)) :=
  let F := aliasFlipSet tc.2.1
  let Q_t := tc.2.2.1.1
  let r_t := tc.2.2.2.val % Q_t
  let B1 := aliasRL1 n tc.1 k.val ∪ aliasMBlk n tc.1
  let B2 := aliasRL2 n tc.1 k.val
  (aliasDomainL n tc.1 k).filter fun X =>
    ((modValF w_mod F (X ∩ B1)).val + (modValF w_mod F (X ∩ B2)).val) % Q_t =
      (r_t + if cL then M_G else 0) % Q_t

/-- Inner 2-level MitM candidate list for `aliasListR` with outer carry `carry` and inner `cR`. -/
noncomputable def aliasCandR {M_G n : ℕ} (w_mod : Fin n → ZMod M_G)
    (tgt_mod : ZMod M_G) (tc : AliasTrialCoin n) (k : Fin (aliasS0 n + 1))
    (carry cR : Bool) : Finset (Finset (Fin n)) :=
  let F := aliasFlipSet tc.2.1
  let Q_t := tc.2.2.1.1
  let r_t := tc.2.2.2.val % Q_t
  let B1 := aliasRR1 n tc.1 k.val ∪ aliasMBlk n tc.1
  let B2 := aliasRR2 n tc.1 k.val
  let tgtV := (tgtModF w_mod tgt_mod F).val + (if carry then M_G else 0) +
    (if cR then M_G else 0)
  (aliasDomainR n tc.1 k).filter fun Y =>
    ((modValF w_mod F (Y ∩ B1)).val + (modValF w_mod F (Y ∩ B2)).val + r_t) % Q_t = tgtV % Q_t

/-- Nonzero-discrepancy matched pairs visited by the exact-key-grouped outer join. -/
noncomputable def aliasMatchPairs {M_G n : ℕ} (w_mod : Fin n → ZMod M_G)
    (tgt_mod : ZMod M_G) (isNonzeroDisc : Finset (Fin n) → Finset (Fin n) → Finset (Fin n) → Bool)
    (tc : AliasTrialCoin n) (k : Fin (aliasS0 n + 1)) (carry : Bool) :
    Finset (Finset (Fin n) × Finset (Fin n)) :=
  let F := aliasFlipSet tc.2.1
  (aliasListL w_mod tc k ×ˢ aliasListR w_mod tgt_mod tc k carry).filter fun p =>
    modValF w_mod F p.1 + modValF w_mod F p.2 = tgtModF w_mod tgt_mod F ∧
    isNonzeroDisc F p.1 p.2 = true

/-- Aliases emitted by a single Phase 4 trial `tc`. -/
noncomputable def aliasTrialOut {M_G n : ℕ} (w_mod : Fin n → ZMod M_G)
    (tgt_mod : ZMod M_G) (isNonzeroDisc : Finset (Fin n) → Finset (Fin n) → Finset (Fin n) → Bool)
    (tc : AliasTrialCoin n) : Finset (Finset (Fin n)) :=
  let F := aliasFlipSet tc.2.1
  Finset.univ.biUnion fun k : Fin (aliasS0 n + 1) =>
    Finset.univ.biUnion fun carry : Bool =>
      ((aliasMatchPairs w_mod tgt_mod isNonzeroDisc tc k carry).filter fun p =>
        Disjoint p.1 p.2).image fun p => symmDiff (p.1 ∪ p.2) F

/-- Honest raw work counter for a single Phase 4 trial `tc`: charges `(n + 1)` operations per
2-level MitM table entry, per inner-carry candidate entry, and per nonzero-discrepancy match. -/
noncomputable def aliasTrialRawWork {M_G n : ℕ} (w_mod : Fin n → ZMod M_G)
    (tgt_mod : ZMod M_G) (isNonzeroDisc : Finset (Fin n) → Finset (Fin n) → Finset (Fin n) → Bool)
    (tc : AliasTrialCoin n) : ℝ :=
  ∑ k : Fin (aliasS0 n + 1),
    ((n : ℝ) + 1) * (
      (2 : ℝ) ^ (aliasRL1 n tc.1 k.val).card * (Nat.choose (aliasM n) k.val : ℝ) +
      (2 : ℝ) ^ (aliasRL2 n tc.1 k.val).card +
      (2 : ℝ) ^ (aliasRR1 n tc.1 k.val).card *
        (Nat.choose (aliasM n) (aliasS0 n - k.val) : ℝ) +
      (2 : ℝ) ^ (aliasRR2 n tc.1 k.val).card +
      (∑ cL : Bool, ((aliasCandL w_mod tc k cL).card : ℝ)) +
      (∑ carry : Bool, ∑ cR : Bool, ((aliasCandR w_mod tgt_mod tc k carry cR).card : ℝ)) +
      (∑ carry : Bool, ((aliasMatchPairs w_mod tgt_mod isNonzeroDisc tc k carry).card : ℝ)))

lemma aliasTrialRawWork_nonneg {M_G n : ℕ} (w_mod : Fin n → ZMod M_G)
    (tgt_mod : ZMod M_G) (isNonzeroDisc : Finset (Fin n) → Finset (Fin n) → Finset (Fin n) → Bool)
    (tc : AliasTrialCoin n) :
    0 ≤ aliasTrialRawWork w_mod tgt_mod isNonzeroDisc tc := by
  unfold aliasTrialRawWork
  refine Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) ?_
  refine add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_)
    ?_) ?_ <;> positivity

/-- Every alias emitted by a single trial is already paid for `(n + 1)` times inside
`aliasTrialRawWork`. -/
lemma aliasTrialOut_card_mul_le_rawWork {M_G n : ℕ} (w_mod : Fin n → ZMod M_G)
    (tgt_mod : ZMod M_G) (isNonzeroDisc : Finset (Fin n) → Finset (Fin n) → Finset (Fin n) → Bool)
    (tc : AliasTrialCoin n) :
    ((n : ℝ) + 1) * ((aliasTrialOut w_mod tgt_mod isNonzeroDisc tc).card : ℝ) ≤
      aliasTrialRawWork w_mod tgt_mod isNonzeroDisc tc := by
  classical
  have hcard : (aliasTrialOut w_mod tgt_mod isNonzeroDisc tc).card ≤
      ∑ k : Fin (aliasS0 n + 1), ∑ carry : Bool,
        (aliasMatchPairs w_mod tgt_mod isNonzeroDisc tc k carry).card := by
    unfold aliasTrialOut
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun k _ => ?_)
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun carry _ => ?_)
    exact Finset.card_image_le.trans (Finset.card_filter_le _ _)
  have hcast : ((n : ℝ) + 1) * ((aliasTrialOut w_mod tgt_mod isNonzeroDisc tc).card : ℝ) ≤
      ∑ k : Fin (aliasS0 n + 1), ((n : ℝ) + 1) *
        ∑ carry : Bool, ((aliasMatchPairs w_mod tgt_mod isNonzeroDisc tc k carry).card : ℝ) := by
    have hR : ((aliasTrialOut w_mod tgt_mod isNonzeroDisc tc).card : ℝ) ≤
        ∑ k : Fin (aliasS0 n + 1), ∑ carry : Bool,
          ((aliasMatchPairs w_mod tgt_mod isNonzeroDisc tc k carry).card : ℝ) := by
      exact_mod_cast hcard
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hR (by positivity)
  refine hcast.trans ?_
  unfold aliasTrialRawWork
  refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hnn : (0 : ℝ) ≤
      (2 : ℝ) ^ (aliasRL1 n tc.1 k.val).card * (Nat.choose (aliasM n) k.val : ℝ) +
      (2 : ℝ) ^ (aliasRL2 n tc.1 k.val).card +
      (2 : ℝ) ^ (aliasRR1 n tc.1 k.val).card *
        (Nat.choose (aliasM n) (aliasS0 n - k.val) : ℝ) +
      (2 : ℝ) ^ (aliasRR2 n tc.1 k.val).card +
      (∑ cL : Bool, ((aliasCandL w_mod tc k cL).card : ℝ)) +
      (∑ carry : Bool, ∑ cR : Bool, ((aliasCandR w_mod tgt_mod tc k carry cR).card : ℝ)) := by
    refine add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_) ?_ <;>
      positivity
  linarith

/-- **Soundness of Single-Trial Emission:** every `I ∈ aliasTrialOut` satisfies the modular target
equation and has a disjoint nonzero-discrepancy witness. -/
theorem aliasTrialOut_sound {M_G n : ℕ} (w_mod : Fin n → ZMod M_G)
    (tgt_mod : ZMod M_G) (isNonzeroDisc : Finset (Fin n) → Finset (Fin n) → Finset (Fin n) → Bool)
    (tc : AliasTrialCoin n) {I : Finset (Fin n)}
    (hI : I ∈ aliasTrialOut w_mod tgt_mod isNonzeroDisc tc) :
    ∑ i ∈ I, w_mod i = tgt_mod ∧
    ∃ X_L X_R, Disjoint X_L X_R ∧ symmDiff (X_L ∪ X_R) (aliasFlipSet tc.2.1) = I ∧
      isNonzeroDisc (aliasFlipSet tc.2.1) X_L X_R = true := by
  classical
  unfold aliasTrialOut at hI
  rcases Finset.mem_biUnion.mp hI with ⟨k, _, hk⟩
  rcases Finset.mem_biUnion.mp hk with ⟨carry, _, hc⟩
  rcases Finset.mem_image.mp hc with ⟨⟨X_L, X_R⟩, hp, rfl⟩
  rcases Finset.mem_filter.mp hp with ⟨hpM, hdisj⟩
  unfold aliasMatchPairs at hpM
  rcases Finset.mem_filter.mp hpM with ⟨_, hmod, hnz⟩
  refine ⟨?_, X_L, X_R, hdisj, rfl, hnz⟩
  rw [← modValF_eq_tgtModF_iff w_mod tgt_mod (aliasFlipSet tc.2.1) (X_L ∪ X_R),
    modValF_union_disjoint w_mod _ hdisj]
  exact hmod

/-! ### Part 3: Exact `rIdx`-Averaged List Size & Matched-Pair Bounds -/

private lemma card_fin_mod_eq_one {Q : ℕ} (hQ : 0 < Q) (a b : ℕ) :
    ((Finset.univ : Finset (Fin Q)).filter fun r : Fin Q => (a + r.val) % Q = b % Q).card = 1 := by
  have : NeZero Q := ⟨hQ.ne'⟩
  set r₀ : Fin Q := ⟨((b % Q) + Q - (a % Q)) % Q, Nat.mod_lt _ hQ⟩
  have huniq : ∀ r : Fin Q, (a + r.val) % Q = b % Q ↔ r = r₀ := fun r => by
    have hcast : ((a + r.val) % Q = b % Q) ↔
        ((a : ZMod Q) + (r.val : ZMod Q) = (b : ZMod Q)) := by
      rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff, Nat.ModEq]
    have hcast0 : ((a : ZMod Q) + (r.val : ZMod Q) = (b : ZMod Q)) ↔
        ((r.val : ZMod Q) = (b : ZMod Q) - (a : ZMod Q)) := by
      constructor
      · intro h; rw [← h]; ring
      · intro h; rw [h]; ring
    have hr₀_cast : (r₀.val : ZMod Q) = (b : ZMod Q) - (a : ZMod Q) := by
      dsimp only [r₀]
      rw [ZMod.natCast_mod]
      have hle : a % Q ≤ b % Q + Q := le_trans (Nat.mod_lt a hQ).le (Nat.le_add_left _ _)
      rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_mod, ZMod.natCast_self]
      ring
    rw [hcast, hcast0, ← hr₀_cast]
    constructor
    · intro h
      have hmod := (ZMod.natCast_eq_natCast_iff r.val r₀.val Q).mp h
      rw [Nat.ModEq, Nat.mod_eq_of_lt r.isLt, Nat.mod_eq_of_lt r₀.isLt] at hmod
      exact Fin.ext hmod
    · intro h; rw [h]
  have hfilt : (Finset.univ.filter fun r : Fin Q => (a + r.val) % Q = b % Q) = {r₀} := by
    ext r; simp [huniq]
  rw [hfilt, Finset.card_singleton]

private lemma unifProb_rIdx_add_mod_eq {L_q : ℕ} (q : {p : ℕ // p ∈ dyadicPrimePool L_q})
    (a b : ℕ) :
    unifProb (fun rIdx : Fin (dyadicPrimeProd L_q) => (a + rIdx.val % q.1) % q.1 = b % q.1) =
      1 / (q.1 : ℝ) := by
  have hQpos : 0 < q.1 := (dyadicPrimePool_prime q.2).pos
  have hdvd : q.1 ∣ dyadicPrimeProd L_q := dvd_dyadicPrimeProd q.2
  have hpush := unifProb_fin_mod_dvd hQpos (dyadicPrimeProd_pos L_q) hdvd
    (fun r : Fin q.1 => (a + r.val) % q.1 = b % q.1)
  have hrew : (fun rIdx : Fin (dyadicPrimeProd L_q) => (a + rIdx.val % q.1) % q.1 = b % q.1) =
      fun rIdx => (a + (⟨rIdx.val % q.1, Nat.mod_lt _ hQpos⟩ : Fin q.1).val) % q.1 = b % q.1 := rfl
  rw [hrew, hpush, unifProb_eq_card_div, Fintype.card_fin, card_fin_mod_eq_one hQpos a b,
    Nat.cast_one]

/-- Exact `rIdx`-average of `|aliasCandL|` equals `|aliasDomainL| / q.1`. -/
theorem expected_aliasCandL_rIdx {M_G n : ℕ} (w_mod : Fin n → ZMod M_G)
    (σ : Equiv.Perm (Fin n)) (f : Fin n → Bool)
    (q : {p : ℕ // p ∈ dyadicPrimePool (aliasLq n)}) (k : Fin (aliasS0 n + 1)) (cL : Bool) :
    unifAvg (fun rIdx : Fin (dyadicPrimeProd (aliasLq n)) =>
        ((aliasCandL w_mod (σ, f, q, rIdx) k cL).card : ℝ)) =
      ((aliasDomainL n σ k).card : ℝ) / (q.1 : ℝ) := by
  classical
  let _ : Nonempty (Fin (dyadicPrimeProd (aliasLq n))) := ⟨⟨0, dyadicPrimeProd_pos (aliasLq n)⟩⟩
  set F := aliasFlipSet f
  set B1 := aliasRL1 n σ k.val ∪ aliasMBlk n σ
  set B2 := aliasRL2 n σ k.val
  have hcard : ∀ rIdx : Fin (dyadicPrimeProd (aliasLq n)),
      ((aliasCandL w_mod (σ, f, q, rIdx) k cL).card : ℝ) =
      ∑ X ∈ aliasDomainL n σ k,
        if ((if cL then M_G else 0) + rIdx.val % q.1) % q.1 =
          ((modValF w_mod F (X ∩ B1)).val + (modValF w_mod F (X ∩ B2)).val) % q.1
        then (1 : ℝ) else 0 := fun rIdx => by
    unfold aliasCandL
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun X _ => ?_
    have hiff : (((modValF w_mod F (X ∩ B1)).val + (modValF w_mod F (X ∩ B2)).val) % q.1 =
        (rIdx.val % q.1 + if cL then M_G else 0) % q.1) ↔
        (((if cL then M_G else 0) + rIdx.val % q.1) % q.1 =
          ((modValF w_mod F (X ∩ B1)).val + (modValF w_mod F (X ∩ B2)).val) % q.1) := by
      rw [add_comm (rIdx.val % q.1), eq_comm]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact if_congr hiff rfl rfl
  simp_rw [hcard]
  rw [unifAvg_sum]
  have hterm : ∀ X ∈ aliasDomainL n σ k,
      unifAvg (fun rIdx : Fin (dyadicPrimeProd (aliasLq n)) =>
        if ((if cL then M_G else 0) + rIdx.val % q.1) % q.1 =
          ((modValF w_mod F (X ∩ B1)).val + (modValF w_mod F (X ∩ B2)).val) % q.1
        then (1 : ℝ) else 0) = 1 / (q.1 : ℝ) := fun X _ => by
    rw [← unifProb_eq_unifAvg]
    exact unifProb_rIdx_add_mod_eq q (if cL then M_G else 0)
      ((modValF w_mod F (X ∩ B1)).val + (modValF w_mod F (X ∩ B2)).val)
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one_div]

/-- Exact `rIdx`-average of `|aliasCandR|` equals `|aliasDomainR| / q.1`. -/
theorem expected_aliasCandR_rIdx {M_G n : ℕ} (w_mod : Fin n → ZMod M_G)
    (tgt_mod : ZMod M_G) (σ : Equiv.Perm (Fin n)) (f : Fin n → Bool)
    (q : {p : ℕ // p ∈ dyadicPrimePool (aliasLq n)}) (k : Fin (aliasS0 n + 1))
    (carry cR : Bool) :
    unifAvg (fun rIdx : Fin (dyadicPrimeProd (aliasLq n)) =>
        ((aliasCandR w_mod tgt_mod (σ, f, q, rIdx) k carry cR).card : ℝ)) =
      ((aliasDomainR n σ k).card : ℝ) / (q.1 : ℝ) := by
  classical
  let _ : Nonempty (Fin (dyadicPrimeProd (aliasLq n))) := ⟨⟨0, dyadicPrimeProd_pos (aliasLq n)⟩⟩
  set F := aliasFlipSet f
  set B1 := aliasRR1 n σ k.val ∪ aliasMBlk n σ
  set B2 := aliasRR2 n σ k.val
  set tgtV := (tgtModF w_mod tgt_mod F).val + (if carry then M_G else 0) + (if cR then M_G else 0)
  have hcard : ∀ rIdx : Fin (dyadicPrimeProd (aliasLq n)),
      ((aliasCandR w_mod tgt_mod (σ, f, q, rIdx) k carry cR).card : ℝ) =
      ∑ Y ∈ aliasDomainR n σ k,
        if (((modValF w_mod F (Y ∩ B1)).val + (modValF w_mod F (Y ∩ B2)).val) +
            rIdx.val % q.1) % q.1 = tgtV % q.1
        then (1 : ℝ) else 0 := fun rIdx => by
    unfold aliasCandR
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun Y _ => ?_
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rfl
  simp_rw [hcard]
  rw [unifAvg_sum]
  have hterm : ∀ Y ∈ aliasDomainR n σ k,
      unifAvg (fun rIdx : Fin (dyadicPrimeProd (aliasLq n)) =>
        if (((modValF w_mod F (Y ∩ B1)).val + (modValF w_mod F (Y ∩ B2)).val) +
            rIdx.val % q.1) % q.1 = tgtV % q.1
        then (1 : ℝ) else 0) = 1 / (q.1 : ℝ) := fun Y _ => by
    rw [← unifProb_eq_unifAvg]
    exact unifProb_rIdx_add_mod_eq q
      ((modValF w_mod F (Y ∩ B1)).val + (modValF w_mod F (Y ∩ B2)).val) tgtV
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one_div]

/-- `rIdx`-averaged nonzero-discrepancy matched-pair bound: each outer matching pair `(X_L, X_R)`
can only enter `aliasMatchPairs` when `rIdx.val % q.1 = (modValF X_L).val % q.1`, which has exact
probability `1 / q.1`. -/
theorem expected_aliasMatchPairs_rIdx_le {M_G n : ℕ} (w_mod : Fin n → ZMod M_G)
    (tgt_mod : ZMod M_G) (isNonzeroDisc : Finset (Fin n) → Finset (Fin n) → Finset (Fin n) → Bool)
    (σ : Equiv.Perm (Fin n)) (f : Fin n → Bool)
    (q : {p : ℕ // p ∈ dyadicPrimePool (aliasLq n)}) (k : Fin (aliasS0 n + 1)) (carry : Bool) :
    unifAvg (fun rIdx : Fin (dyadicPrimeProd (aliasLq n)) =>
        ((aliasMatchPairs w_mod tgt_mod isNonzeroDisc (σ, f, q, rIdx) k carry).card : ℝ)) ≤
      (((aliasDomainL n σ k ×ˢ aliasDomainR n σ k).filter fun p =>
        modValF w_mod (aliasFlipSet f) p.1 + modValF w_mod (aliasFlipSet f) p.2 =
          tgtModF w_mod tgt_mod (aliasFlipSet f) ∧
        isNonzeroDisc (aliasFlipSet f) p.1 p.2 = true).card : ℝ) / (q.1 : ℝ) := by
  classical
  let _ : Nonempty (Fin (dyadicPrimeProd (aliasLq n))) := ⟨⟨0, dyadicPrimeProd_pos (aliasLq n)⟩⟩
  set F := aliasFlipSet f
  set AllM := (aliasDomainL n σ k ×ˢ aliasDomainR n σ k).filter fun p =>
    modValF w_mod F p.1 + modValF w_mod F p.2 = tgtModF w_mod tgt_mod F ∧
    isNonzeroDisc F p.1 p.2 = true
  have hsub : ∀ rIdx : Fin (dyadicPrimeProd (aliasLq n)),
      ((aliasMatchPairs w_mod tgt_mod isNonzeroDisc (σ, f, q, rIdx) k carry).card : ℝ) ≤
      ∑ p ∈ AllM, if (0 + rIdx.val % q.1) % q.1 = (modValF w_mod F p.1).val % q.1
        then (1 : ℝ) else 0 := fun rIdx => by
    have hinc : aliasMatchPairs w_mod tgt_mod isNonzeroDisc (σ, f, q, rIdx) k carry ⊆
        AllM.filter fun p => (0 + rIdx.val % q.1) % q.1 = (modValF w_mod F p.1).val % q.1 := by
      intro p hp
      unfold aliasMatchPairs at hp
      rcases Finset.mem_filter.mp hp with ⟨hprod, hmod, hnz⟩
      rcases Finset.mem_product.mp hprod with ⟨hL, hR⟩
      unfold aliasListL at hL
      unfold aliasListR at hR
      rcases Finset.mem_filter.mp hL with ⟨hDL, hmodL⟩
      rcases Finset.mem_filter.mp hR with ⟨hDR, _⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hDL, hDR⟩,
        hmod, hnz⟩, ?_⟩
      rw [zero_add, Nat.mod_mod, hmodL]
    have hle : (aliasMatchPairs w_mod tgt_mod isNonzeroDisc (σ, f, q, rIdx) k carry).card ≤
        (AllM.filter fun p =>
          (0 + rIdx.val % q.1) % q.1 = (modValF w_mod F p.1).val % q.1).card :=
      Finset.card_le_card hinc
    refine (Nat.cast_le.mpr hle).trans ?_
    rw [Finset.card_filter, Nat.cast_sum]
    exact le_of_eq (Finset.sum_congr rfl fun _ _ => by
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero])
  refine (unifAvg_le_of_pointwise hsub).trans ?_
  rw [unifAvg_sum]
  have hterm : ∀ p ∈ AllM,
      unifAvg (fun rIdx : Fin (dyadicPrimeProd (aliasLq n)) =>
        if (0 + rIdx.val % q.1) % q.1 = (modValF w_mod F p.1).val % q.1
        then (1 : ℝ) else 0) = 1 / (q.1 : ℝ) := fun p _ => by
    rw [← unifProb_eq_unifAvg]
    exact unifProb_rIdx_add_mod_eq q 0 (modValF w_mod F p.1).val
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one_div]

/-- Deterministic bound on the non-collision part of `E_{rIdx}[aliasTrialRawWork]`:
for any `n >= 500` and fixed `(σ, f, q)`, the `rIdx`-average of the build + candidate-list work
terms in `aliasTrialRawWork` is bounded by `aliasTrialBuildListBound n`. -/
noncomputable def aliasTrialBuildListBound (n : ℕ) : ℝ :=
  let m := aliasM n
  let s0 := aliasS0 n
  ((s0 : ℝ) + 1) * ((n : ℝ) + 1) * (
    6 * (2 : ℝ) ^ ((n : ℝ) / 4 + (m : ℝ)) +
    12 * (2 : ℝ) ^ ((((n - m : ℕ) : ℝ) / 2) + (m : ℝ) * binEntropy2 ((14 / 37 : ℝ) / 2) -
      (aliasLq n : ℝ)))

lemma aliasTrialBuildListBound_def (n : ℕ) :
    aliasTrialBuildListBound n =
      ((aliasS0 n : ℝ) + 1) * ((n : ℝ) + 1) * (
        6 * (2 : ℝ) ^ ((n : ℝ) / 4 + (aliasM n : ℝ)) +
        12 * (2 : ℝ) ^ ((((n - aliasM n : ℕ) : ℝ) / 2) +
          (aliasM n : ℝ) * binEntropy2 ((14 / 37 : ℝ) / 2) - (aliasLq n : ℝ))) := by rfl

lemma aliasTrialBuildListBound_nonneg (n : ℕ) : 0 ≤ aliasTrialBuildListBound n := by
  rw [aliasTrialBuildListBound_def]; positivity

theorem expected_aliasTrialRawWork_rIdx_le {M_G n : ℕ} (hn : 500 ≤ n)
    (w_mod : Fin n → ZMod M_G) (tgt_mod : ZMod M_G)
    (isNonzeroDisc : Finset (Fin n) → Finset (Fin n) → Finset (Fin n) → Bool)
    (σ : Equiv.Perm (Fin n)) (f : Fin n → Bool)
    (q : {p : ℕ // p ∈ dyadicPrimePool (aliasLq n)}) :
    unifAvg (fun rIdx : Fin (dyadicPrimeProd (aliasLq n)) =>
        aliasTrialRawWork w_mod tgt_mod isNonzeroDisc (σ, f, q, rIdx)) ≤
      aliasTrialBuildListBound n +
      ((n : ℝ) + 1) * (2 / (2 : ℝ) ^ aliasLq n) *
        ∑ k : Fin (aliasS0 n + 1),
          (((aliasDomainL n σ k ×ˢ aliasDomainR n σ k).filter fun p =>
            modValF w_mod (aliasFlipSet f) p.1 + modValF w_mod (aliasFlipSet f) p.2 =
              tgtModF w_mod tgt_mod (aliasFlipSet f) ∧
            isNonzeroDisc (aliasFlipSet f) p.1 p.2 = true).card : ℝ) := by
  classical
  let _ : Nonempty (Fin (dyadicPrimeProd (aliasLq n))) := ⟨⟨0, dyadicPrimeProd_pos (aliasLq n)⟩⟩
  have hLq14 : 14 ≤ aliasLq n := aliasLq_ge_14 n
  have hQb := dyadicPrimePool_bounds hLq14 q.2
  have hQ_ge : (2 : ℝ) ^ aliasLq n ≤ (q.1 : ℝ) := by exact_mod_cast hQb.1.le
  have h2Lq_pos : (0 : ℝ) < (2 : ℝ) ^ aliasLq n := by positivity
  unfold aliasTrialRawWork
  rw [unifAvg_sum]
  have hk_bound : ∀ k : Fin (aliasS0 n + 1),
      unifAvg (fun rIdx : Fin (dyadicPrimeProd (aliasLq n)) =>
        ((n : ℝ) + 1) * (
          (2 : ℝ) ^ (aliasRL1 n σ k.val).card * (Nat.choose (aliasM n) k.val : ℝ) +
          (2 : ℝ) ^ (aliasRL2 n σ k.val).card +
          (2 : ℝ) ^ (aliasRR1 n σ k.val).card *
            (Nat.choose (aliasM n) (aliasS0 n - k.val) : ℝ) +
          (2 : ℝ) ^ (aliasRR2 n σ k.val).card +
          (∑ cL : Bool, ((aliasCandL w_mod (σ, f, q, rIdx) k cL).card : ℝ)) +
          (∑ carry : Bool, ∑ cR : Bool,
            ((aliasCandR w_mod tgt_mod (σ, f, q, rIdx) k carry cR).card : ℝ)) +
          (∑ carry : Bool,
            ((aliasMatchPairs w_mod tgt_mod isNonzeroDisc (σ, f, q, rIdx) k carry).card : ℝ)))) ≤
      ((n : ℝ) + 1) * (
        6 * (2 : ℝ) ^ ((n : ℝ) / 4 + (aliasM n : ℝ)) +
        12 * (2 : ℝ) ^ ((((n - aliasM n : ℕ) : ℝ) / 2) +
          (aliasM n : ℝ) * binEntropy2 ((14 / 37 : ℝ) / 2) - (aliasLq n : ℝ))) +
      ((n : ℝ) + 1) * (2 / (2 : ℝ) ^ aliasLq n) *
        (((aliasDomainL n σ k ×ˢ aliasDomainR n σ k).filter fun p =>
          modValF w_mod (aliasFlipSet f) p.1 + modValF w_mod (aliasFlipSet f) p.2 =
            tgtModF w_mod tgt_mod (aliasFlipSet f) ∧
          isNonzeroDisc (aliasFlipSet f) p.1 p.2 = true).card : ℝ) := fun k => by
    rw [unifAvg_mul_left, unifAvg_add, unifAvg_add, unifAvg_add, unifAvg_const]
    have hsz := aliasSplitNL_size_bounds (by omega : 20 ≤ n) (Nat.lt_succ_iff.mp k.isLt)
    have hcards := alias_block_cards n σ k.val
    have hch1 : (Nat.choose (aliasM n) k.val : ℝ) ≤ (2 : ℝ) ^ aliasM n := by
      have hle := Nat.choose_le_two_pow (aliasM n) k.val
      exact_mod_cast hle
    have hch2 : (Nat.choose (aliasM n) (aliasS0 n - k.val) : ℝ) ≤ (2 : ℝ) ^ aliasM n := by
      have hle := Nat.choose_le_two_pow (aliasM n) (aliasS0 n - k.val)
      exact_mod_cast hle
    have hbuild :
        (2 : ℝ) ^ (aliasRL1 n σ k.val).card * (Nat.choose (aliasM n) k.val : ℝ) +
        (2 : ℝ) ^ (aliasRL2 n σ k.val).card +
        (2 : ℝ) ^ (aliasRR1 n σ k.val).card *
          (Nat.choose (aliasM n) (aliasS0 n - k.val) : ℝ) +
        (2 : ℝ) ^ (aliasRR2 n σ k.val).card ≤
        6 * (2 : ℝ) ^ ((n : ℝ) / 4 + (aliasM n : ℝ)) := by
      have hL1c : (aliasRL1 n σ k.val).card ≤ n / 4 := by rw [hcards.2.2.2.1]; omega
      have hL2c : (aliasRL2 n σ k.val).card ≤ n / 4 + 1 := by rw [hcards.2.2.2.2.1]; omega
      have hR1c : (aliasRR1 n σ k.val).card ≤ n / 4 + 1 := by rw [hcards.2.2.2.2.2.1]; omega
      have hR2c : (aliasRR2 n σ k.val).card ≤ n / 4 + 1 := by rw [hcards.2.2.2.2.2.2]; omega
      have hdiv4 : ((n / 4 : ℕ) : ℝ) ≤ (n : ℝ) / 4 := by
        have h : 4 * (n / 4) ≤ n := Nat.mul_div_le n 4
        have hR : (4 : ℝ) * ((n / 4 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
        linarith
      have hpow_le : ∀ a : ℕ, a ≤ n / 4 + 1 →
          (2 : ℝ) ^ a ≤ 2 * (2 : ℝ) ^ ((n : ℝ) / 4) := fun a ha => by
        calc
          (2 : ℝ) ^ a ≤ (2 : ℝ) ^ (n / 4 + 1) := pow_le_pow_right₀ (by norm_num) ha
          _ = 2 * (2 : ℝ) ^ (n / 4) := by rw [pow_succ'];
          _ ≤ 2 * (2 : ℝ) ^ ((n : ℝ) / 4) := by
                rw [← Real.rpow_natCast]
                exact mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_exponent_le (by norm_num) hdiv4) (by norm_num)
      have hp1 : (2 : ℝ) ^ (aliasRL1 n σ k.val).card ≤ (2 : ℝ) ^ ((n : ℝ) / 4) := by
        calc
          (2 : ℝ) ^ (aliasRL1 n σ k.val).card ≤ (2 : ℝ) ^ (n / 4) :=
            pow_le_pow_right₀ (by norm_num) hL1c
          _ ≤ (2 : ℝ) ^ ((n : ℝ) / 4) := by
            rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hdiv4
      have hp2 := hpow_le _ hL2c
      have hp3 := hpow_le _ hR1c
      have hp4 := hpow_le _ hR2c
      have hrw : (2 : ℝ) ^ ((n : ℝ) / 4 + (aliasM n : ℝ)) =
          (2 : ℝ) ^ ((n : ℝ) / 4) * (2 : ℝ) ^ aliasM n := by
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
      rw [hrw]
      have h1 : (2 : ℝ) ^ (aliasRL1 n σ k.val).card * (Nat.choose (aliasM n) k.val : ℝ) ≤
          (2 : ℝ) ^ ((n : ℝ) / 4) * (2 : ℝ) ^ aliasM n :=
        mul_le_mul hp1 hch1 (by positivity) (by positivity)
      have h3 : (2 : ℝ) ^ (aliasRR1 n σ k.val).card *
          (Nat.choose (aliasM n) (aliasS0 n - k.val) : ℝ) ≤
          2 * ((2 : ℝ) ^ ((n : ℝ) / 4) * (2 : ℝ) ^ aliasM n) := by
        have := mul_le_mul hp3 hch2 (by positivity) (by positivity)
        linarith
      have hm1 : 1 ≤ aliasM n := aliasM_pos (by omega)
      have h2m_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ aliasM n := by
        have : 2 ^ 1 ≤ 2 ^ aliasM n := Nat.pow_le_pow_right (by norm_num) hm1
        exact_mod_cast this
      have h2' : (2 : ℝ) ^ (aliasRL2 n σ k.val).card ≤
          (2 : ℝ) ^ ((n : ℝ) / 4) * (2 : ℝ) ^ aliasM n := by
        have := mul_le_mul_of_nonneg_left h2m_ge2
          (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((n : ℝ) / 4))
        linarith
      have h4' : (2 : ℝ) ^ (aliasRR2 n σ k.val).card ≤
          (2 : ℝ) ^ ((n : ℝ) / 4) * (2 : ℝ) ^ aliasM n := by
        have := mul_le_mul_of_nonneg_left h2m_ge2
          (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((n : ℝ) / 4))
        linarith
      have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 4) * (2 : ℝ) ^ aliasM n := by positivity
      linarith
    have hcL : unifAvg (fun rIdx : Fin (dyadicPrimeProd (aliasLq n)) =>
          ∑ cL : Bool, ((aliasCandL w_mod (σ, f, q, rIdx) k cL).card : ℝ)) ≤
        4 * (2 : ℝ) ^ ((((n - aliasM n : ℕ) : ℝ) / 2) +
          (aliasM n : ℝ) * binEntropy2 ((14 / 37 : ℝ) / 2) - (aliasLq n : ℝ)) := by
      rw [unifAvg_sum]
      simp_rw [expected_aliasCandL_rIdx, Finset.sum_const, Finset.card_univ, Fintype.card_bool,
        nsmul_eq_mul, Nat.cast_ofNat]
      have hdom : ((aliasDomainL n σ k).card : ℝ) ≤
          2 * (2 : ℝ) ^ ((((n - aliasM n : ℕ) : ℝ) / 2) +
            (aliasM n : ℝ) * binEntropy2 ((14 / 37 : ℝ) / 2)) := by
        rw [card_aliasDomainL]; push_cast; exact hsz.2.2.1
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
      calc
        2 * (((aliasDomainL n σ k).card : ℝ) / (q.1 : ℝ))
            ≤ 2 * ((2 * (2 : ℝ) ^ ((((n - aliasM n : ℕ) : ℝ) / 2) +
                (aliasM n : ℝ) * binEntropy2 ((14 / 37 : ℝ) / 2))) / (2 : ℝ) ^ aliasLq n) :=
              mul_le_mul_of_nonneg_left
                (div_le_div₀ (by positivity) hdom h2Lq_pos hQ_ge) (by norm_num)
        _ = _ := by ring
    have hcR : unifAvg (fun rIdx : Fin (dyadicPrimeProd (aliasLq n)) =>
          ∑ carry : Bool, ∑ cR : Bool,
            ((aliasCandR w_mod tgt_mod (σ, f, q, rIdx) k carry cR).card : ℝ)) ≤
        8 * (2 : ℝ) ^ ((((n - aliasM n : ℕ) : ℝ) / 2) +
          (aliasM n : ℝ) * binEntropy2 ((14 / 37 : ℝ) / 2) - (aliasLq n : ℝ)) := by
      rw [unifAvg_sum]
      simp_rw [unifAvg_sum, expected_aliasCandR_rIdx, Finset.sum_const, Finset.card_univ,
        Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat]
      have hdom : ((aliasDomainR n σ k).card : ℝ) ≤
          2 * (2 : ℝ) ^ ((((n - aliasM n : ℕ) : ℝ) / 2) +
            (aliasM n : ℝ) * binEntropy2 ((14 / 37 : ℝ) / 2)) := by
        rw [card_aliasDomainR]; push_cast; exact hsz.2.2.2.1
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
      calc
        2 * (2 * (((aliasDomainR n σ k).card : ℝ) / (q.1 : ℝ)))
            ≤ 2 * (2 * ((2 * (2 : ℝ) ^ ((((n - aliasM n : ℕ) : ℝ) / 2) +
                (aliasM n : ℝ) * binEntropy2 ((14 / 37 : ℝ) / 2))) / (2 : ℝ) ^ aliasLq n)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (div_le_div₀ (by positivity) hdom h2Lq_pos hQ_ge) (by norm_num)) (by norm_num)
        _ = _ := by ring
    have hmatch : unifAvg (fun rIdx : Fin (dyadicPrimeProd (aliasLq n)) =>
          ∑ carry : Bool,
            ((aliasMatchPairs w_mod tgt_mod isNonzeroDisc (σ, f, q, rIdx) k carry).card : ℝ)) ≤
        (2 / (2 : ℝ) ^ aliasLq n) *
          (((aliasDomainL n σ k ×ˢ aliasDomainR n σ k).filter fun p =>
            modValF w_mod (aliasFlipSet f) p.1 + modValF w_mod (aliasFlipSet f) p.2 =
              tgtModF w_mod tgt_mod (aliasFlipSet f) ∧
            isNonzeroDisc (aliasFlipSet f) p.1 p.2 = true).card : ℝ) := by
      rw [unifAvg_sum]
      refine (Finset.sum_le_sum fun carry _ =>
        expected_aliasMatchPairs_rIdx_le w_mod tgt_mod isNonzeroDisc σ f q k carry).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat]
      set Mcard : ℝ :=
        (((aliasDomainL n σ k ×ˢ aliasDomainR n σ k).filter fun p =>
          modValF w_mod (aliasFlipSet f) p.1 + modValF w_mod (aliasFlipSet f) p.2 =
            tgtModF w_mod tgt_mod (aliasFlipSet f) ∧
          isNonzeroDisc (aliasFlipSet f) p.1 p.2 = true).card : ℝ)
      have hdiv : Mcard / (q.1 : ℝ) ≤ Mcard / (2 : ℝ) ^ aliasLq n :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) h2Lq_pos hQ_ge
      calc
        (2 : ℝ) * (Mcard / (q.1 : ℝ)) ≤ (2 : ℝ) * (Mcard / (2 : ℝ) ^ aliasLq n) :=
          mul_le_mul_of_nonneg_left hdiv (by norm_num)
        _ = (2 / (2 : ℝ) ^ aliasLq n) * Mcard := by ring
    have hcomb :
        (2 : ℝ) ^ (aliasRL1 n σ k.val).card * (Nat.choose (aliasM n) k.val : ℝ) +
        (2 : ℝ) ^ (aliasRL2 n σ k.val).card +
        (2 : ℝ) ^ (aliasRR1 n σ k.val).card *
          (Nat.choose (aliasM n) (aliasS0 n - k.val) : ℝ) +
        (2 : ℝ) ^ (aliasRR2 n σ k.val).card +
        unifAvg (fun rIdx : Fin (dyadicPrimeProd (aliasLq n)) =>
          ∑ cL : Bool, ((aliasCandL w_mod (σ, f, q, rIdx) k cL).card : ℝ)) +
        unifAvg (fun rIdx : Fin (dyadicPrimeProd (aliasLq n)) =>
          ∑ carry : Bool, ∑ cR : Bool,
            ((aliasCandR w_mod tgt_mod (σ, f, q, rIdx) k carry cR).card : ℝ)) +
        unifAvg (fun rIdx : Fin (dyadicPrimeProd (aliasLq n)) =>
          ∑ carry : Bool,
            ((aliasMatchPairs w_mod tgt_mod isNonzeroDisc (σ, f, q, rIdx) k carry).card : ℝ)) ≤
        6 * (2 : ℝ) ^ ((n : ℝ) / 4 + (aliasM n : ℝ)) +
        12 * (2 : ℝ) ^ ((((n - aliasM n : ℕ) : ℝ) / 2) +
          (aliasM n : ℝ) * binEntropy2 ((14 / 37 : ℝ) / 2) - (aliasLq n : ℝ)) +
        (2 / (2 : ℝ) ^ aliasLq n) *
          (((aliasDomainL n σ k ×ˢ aliasDomainR n σ k).filter fun p =>
            modValF w_mod (aliasFlipSet f) p.1 + modValF w_mod (aliasFlipSet f) p.2 =
              tgtModF w_mod tgt_mod (aliasFlipSet f) ∧
            isNonzeroDisc (aliasFlipSet f) p.1 p.2 = true).card : ℝ) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
    linarith
  refine (Finset.sum_le_sum fun k _ => hk_bound k).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum]
  unfold aliasTrialBuildListBound
  push_cast
  linarith

/-! ### Part 4: Single-Trial Extraction Lower Bound & `T`-Trial Completeness -/

/-- Elementary threshold `n_s0_gap` beyond which `2^{s0 - theta * m} / (s0 + 1) >= 2^{L_q + 1}`
and `1 - binEntropy2 (s0 / m) <= 43112 / 1000000`. -/
theorem alias_completeness_threshold :
    ∃ n₀ : ℕ, 20000 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      1 - binEntropy2 ((aliasS0 n : ℝ) / (aliasM n : ℝ)) ≤ 43112 / 1000000 ∧
      ((aliasS0 n : ℝ) + 1) * (2 : ℝ) ^ (aliasLq n + 1) ≤
        (2 : ℝ) ^ ((aliasS0 n : ℝ) - (851 / 100000 : ℝ) * (aliasM n : ℝ)) := by
  obtain ⟨n₁, hn₁_20, hn₁⟩ := binEntropy2_s0_div_m_eventually_ge
  have hrate : (0 : ℝ) < ((14 / 37 : ℝ) - 851 / 100000 - 36985 / 100000) * (8802 / 100000) := by
    norm_num
  obtain ⟨n₂, hn₂⟩ := poly_mul_neg_two_rpow_eventually_le 16 1 (by norm_num) hrate
    (by norm_num : (0 : ℝ) < 1)
  let n₀ := max (max 20000 n₁) (max 500 n₂)
  refine ⟨n₀, le_trans (le_max_left _ _) (le_max_left _ _), fun n hn => ?_⟩
  have hn20k : 20000 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn_n1 : n₁ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn_n2 : n₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  refine ⟨hn₁ n hn_n1, ?_⟩
  have hm_b := aliasM_bounds n
  have hs0_b := aliasS0_bounds n
  have hLq_b := aliasLq_bounds (by omega : 500 ≤ n)
  have hgap : ((aliasLq n + 1 : ℕ) : ℝ) -
      ((aliasS0 n : ℝ) - (851 / 100000 : ℝ) * (aliasM n : ℝ)) ≤
      3 - (((14 / 37 : ℝ) - 851 / 100000 - 36985 / 100000) * (8802 / 100000)) * (n : ℝ) := by
    push_cast
    nlinarith [hm_b.1, hs0_b.1, hLq_b.2]
  have hs0_le : (aliasS0 n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
    have hnR : (20000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn20k
    linarith [hs0_b.2, hm_b.2]
  have hpow_neg : 16 * (n : ℝ) ^ 1 *
      (2 : ℝ) ^ (-(((14 / 37 : ℝ) - 851 / 100000 - 36985 / 100000) * (8802 / 100000)) * (n : ℝ))
      ≤ 1 := hn₂ n hn_n2
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ ((aliasS0 n : ℝ) - (851 / 100000 : ℝ) * (aliasM n : ℝ)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  rw [← div_le_one hpos2, mul_div_assoc, ← Real.rpow_natCast,
    ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
  calc
    ((aliasS0 n : ℝ) + 1) *
        (2 : ℝ) ^ (((aliasLq n + 1 : ℕ) : ℝ) -
          ((aliasS0 n : ℝ) - (851 / 100000 : ℝ) * (aliasM n : ℝ)))
        ≤ (2 * (n : ℝ)) *
          (2 : ℝ) ^ (3 - (((14 / 37 : ℝ) - 851 / 100000 - 36985 / 100000) * (8802 / 100000)) *
            (n : ℝ)) :=
          mul_le_mul hs0_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) hgap)
            (Real.rpow_nonneg (by norm_num) _) (by positivity)
    _ = 16 * (n : ℝ) ^ 1 *
        (2 : ℝ) ^ (-(((14 / 37 : ℝ) - 851 / 100000 - 36985 / 100000) * (8802 / 100000)) *
          (n : ℝ)) := by
          have hrw : (3 : ℝ) - (((14 / 37 : ℝ) - 851 / 100000 - 36985 / 100000) * (8802 / 100000)) *
              (n : ℝ) = 3 + (-(((14 / 37 : ℝ) - 851 / 100000 - 36985 / 100000) * (8802 / 100000)) *
              (n : ℝ)) := by ring
          rw [hrw, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          norm_num; ring
    _ ≤ 1 := hpow_neg

/-- Helper: given a fixed `(σ, f)` with `|symmDiff I F ∩ M_blk| = s0` and low deficiency on `S`,
and `GoodMod` on `S`, if `(q, rIdx)` hits the pigeonhole slice `D_set`, then `I ∈ aliasTrialOut`. -/
private lemma hit_pigeonhole_slice_mem_aliasTrialOut {M : Type*} [CommMonoid M] [DecidableEq M]
    {M_G n : ℕ} [NeZero M_G] (w_exact : Fin n → M) (w_mod : Fin n → ZMod M_G)
    (tgt_mod : ZMod M_G) (isNonzeroDisc : Finset (Fin n) → Finset (Fin n) → Finset (Fin n) → Bool)
    (I : Finset (Fin n)) (hI_mod : ∑ i ∈ I, w_mod i = tgt_mod)
    (hI_alias : ∀ F X_L X_R, Disjoint X_L X_R → symmDiff (X_L ∪ X_R) F = I →
      isNonzeroDisc F X_L X_R = true)
    (σ : Equiv.Perm (Fin n)) (f : Fin n → Bool)
    (hS_card : (symmDiff I (aliasFlipSet f) ∩ aliasMBlk n σ).card = aliasS0 n)
    (hGoodMod : ∀ Y₁ ⊆ symmDiff I (aliasFlipSet f) ∩ aliasMBlk n σ,
      ∀ Y₂ ⊆ symmDiff I (aliasFlipSet f) ∩ aliasMBlk n σ,
      (∑ i ∈ Y₁, w_mod i = ∑ i ∈ Y₂, w_mod i) → ∏ i ∈ Y₁, w_exact i = ∏ i ∈ Y₂, w_exact i) :
    ∃ _kStar : Fin (aliasS0 n + 1), ∃ D_set : Finset (ZMod M_G),
      (monoidSupport w_exact (symmDiff I (aliasFlipSet f) ∩ aliasMBlk n σ)).card ≤
        (aliasS0 n + 1) * D_set.card ∧
      ∀ (q : {p : ℕ // p ∈ dyadicPrimePool (aliasLq n)})
        (rIdx : Fin (dyadicPrimeProd (aliasLq n))),
        (∃ d ∈ D_set, d.val % q.1 = rIdx.val % q.1) →
        I ∈ aliasTrialOut w_mod tgt_mod isNonzeroDisc (σ, f, q, rIdx) := by
  classical
  set F := aliasFlipSet f
  set J := symmDiff I F
  set S := J ∩ aliasMBlk n σ
  have hS_pow : (S.powerset.image fun X => modValF w_mod F X).card ≤
      ∑ k : Fin (aliasS0 n + 1),
        ((S.powersetCard k.val).image fun X => modValF w_mod F X).card := by
    have hsub : S.powerset.image (fun X => modValF w_mod F X) ⊆
        Finset.univ.biUnion fun k : Fin (aliasS0 n + 1) =>
          (S.powersetCard k.val).image fun X => modValF w_mod F X := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨X, hX, rfl⟩
      have hXS := Finset.mem_powerset.mp hX
      have hXc : X.card < aliasS0 n + 1 :=
        Nat.lt_succ_of_le ((Finset.card_le_card hXS).trans_eq hS_card)
      refine Finset.mem_biUnion.mpr ⟨⟨X.card, hXc⟩, Finset.mem_univ _,
        Finset.mem_image.mpr ⟨X, Finset.mem_powersetCard.mpr ⟨hXS, rfl⟩, rfl⟩⟩
    exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hne : (Finset.univ : Finset (Fin (aliasS0 n + 1))).Nonempty :=
    ⟨⟨0, Nat.succ_pos _⟩, Finset.mem_univ _⟩
  obtain ⟨kStar, _, hkMax⟩ := Finset.exists_max_image Finset.univ
    (fun k : Fin (aliasS0 n + 1) => ((S.powersetCard k.val).image fun X => modValF w_mod F X).card)
    hne
  have hcard_kStar : (monoidSupport w_exact S).card ≤
      (aliasS0 n + 1) * ((S.powersetCard kStar.val).image fun X => modValF w_mod F X).card := by
    have hsum_le : ∑ k : Fin (aliasS0 n + 1),
        ((S.powersetCard k.val).image fun X => modValF w_mod F X).card ≤
        (aliasS0 n + 1) * ((S.powersetCard kStar.val).image fun X => modValF w_mod F X).card := by
      calc
        ∑ k : Fin (aliasS0 n + 1),
            ((S.powersetCard k.val).image fun X => modValF w_mod F X).card
            ≤ ∑ _k : Fin (aliasS0 n + 1),
              ((S.powersetCard kStar.val).image fun X => modValF w_mod F X).card :=
              Finset.sum_le_sum fun k _ => hkMax k (Finset.mem_univ k)
        _ = (aliasS0 n + 1) *
              ((S.powersetCard kStar.val).image fun X => modValF w_mod F X).card := by
              simp [Finset.sum_const, smul_eq_mul]
    exact ((card_image_modValF_ge w_exact w_mod F S hGoodMod).trans hS_pow).trans hsum_le
  set X0 := J ∩ aliasRL n σ kStar.val
  set D_set : Finset (ZMod M_G) :=
    (S.powersetCard kStar.val).image fun X => modValF w_mod F (X0 ∪ X)
  have hD_card : D_set.card =
      ((S.powersetCard kStar.val).image fun X => modValF w_mod F X).card := by
    have hdisj_X0 : ∀ X ∈ S.powersetCard kStar.val, Disjoint X0 X := fun X hX => by
      have hXS := (Finset.mem_powersetCard.mp hX).1
      exact Finset.disjoint_left.mpr fun i hi0 hiX =>
        Finset.disjoint_right.mp (alias_blocks_disjoint_union σ kStar.val).1
          (Finset.mem_inter.mp hi0).2 (Finset.mem_inter.mp (hXS hiX)).2
    have hshift : D_set = ((S.powersetCard kStar.val).image fun X => modValF w_mod F X).image
        (fun v => modValF w_mod F X0 + v) := by
      rw [Finset.image_image]
      refine Finset.image_congr fun X hX => ?_
      exact modValF_union_disjoint w_mod F (hdisj_X0 X hX)
    rw [hshift, Finset.card_image_of_injective _ (fun a b h => add_left_cancel h)]
  refine ⟨kStar, D_set, by rwa [hD_card], fun q rIdx ⟨d, hd, hhit⟩ => ?_⟩
  rcases Finset.mem_image.mp hd with ⟨X, hX, rfl⟩
  rcases Finset.mem_powersetCard.mp hX with ⟨hXS, hXcard⟩
  set X_L := X0 ∪ X
  set X_R := (J ∩ aliasRR n σ kStar.val) ∪ (S \ X)
  have hblks := alias_blocks_disjoint_union σ kStar.val
  have hX_subM : X ⊆ aliasMBlk n σ := hXS.trans Finset.inter_subset_right
  have hSX_subM : S \ X ⊆ aliasMBlk n σ := Finset.sdiff_subset.trans Finset.inter_subset_right
  have hSX_card : (S \ X).card = aliasS0 n - kStar.val := by
    rw [Finset.card_sdiff_of_subset hXS, hS_card, hXcard]
  have hXL_dom : X_L ∈ aliasDomainL n σ kStar :=
    Finset.mem_image.mpr ⟨(X0, X), Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
       Finset.mem_powersetCard.mpr ⟨hX_subM, hXcard⟩⟩, rfl⟩
  have hXR_dom : X_R ∈ aliasDomainR n σ kStar :=
    Finset.mem_image.mpr ⟨(J ∩ aliasRR n σ kStar.val, S \ X), Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
       Finset.mem_powersetCard.mpr ⟨hSX_subM, hSX_card⟩⟩, rfl⟩
  have hdisj_LR : Disjoint X_L X_R := by
    rw [Finset.disjoint_left]
    intro i hiL hiR
    rcases Finset.mem_union.mp hiL with h1 | h2 <;> rcases Finset.mem_union.mp hiR with h3 | h4
    · exact Finset.disjoint_left.mp hblks.2.2.1
        (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h3).2
    · exact Finset.disjoint_right.mp hblks.1 (Finset.mem_inter.mp h1).2 (hSX_subM h4)
    · exact Finset.disjoint_left.mp hblks.2.1 (hX_subM h2) (Finset.mem_inter.mp h3).2
    · exact (Finset.mem_sdiff.mp h4).2 h2
  have hunion_LR : X_L ∪ X_R = J := by
    ext i
    simp only [X_L, X_R, X0, S, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · rintro ((⟨hJ, _⟩ | hX) | (⟨hJ, _⟩ | ⟨⟨hJ, _⟩, _⟩))
      · exact hJ
      · exact (Finset.mem_inter.mp (hXS hX)).1
      · exact hJ
      · exact hJ
    · intro hiJ
      have huniv : i ∈ aliasMBlk n σ ∪ aliasRL n σ kStar.val ∪ aliasRR n σ kStar.val := by
        rw [hblks.2.2.2]; exact Finset.mem_univ i
      rcases Finset.mem_union.mp huniv with h12 | h3
      · rcases Finset.mem_union.mp h12 with hM | hL
        · by_cases hiX : i ∈ X
          · exact Or.inl (Or.inr hiX)
          · exact Or.inr (Or.inr ⟨⟨hiJ, hM⟩, hiX⟩)
        · exact Or.inl (Or.inl ⟨hiJ, hL⟩)
      · exact Or.inr (Or.inl ⟨hiJ, h3⟩)
  have hsymm : symmDiff (X_L ∪ X_R) F = I := by
    rw [hunion_LR]; exact symmDiff_symmDiff_cancel_right F I
  have hmod_sum : modValF w_mod F X_L + modValF w_mod F X_R = tgtModF w_mod tgt_mod F := by
    rw [← modValF_union_disjoint w_mod F hdisj_LR, modValF_eq_tgtModF_iff, hsymm]
    exact hI_mod
  have hXL_list : X_L ∈ aliasListL w_mod (σ, f, q, rIdx) kStar :=
    Finset.mem_filter.mpr ⟨hXL_dom, hhit⟩
  let carry : Bool := decide (M_G ≤ (modValF w_mod F X_L).val + (modValF w_mod F X_R).val)
  have hval_add : (modValF w_mod F X_L).val + (modValF w_mod F X_R).val =
      (tgtModF w_mod tgt_mod F).val + if carry then M_G else 0 := by
    have hltL : (modValF w_mod F X_L).val < M_G := ZMod.val_lt _
    have hltR : (modValF w_mod F X_R).val < M_G := ZMod.val_lt _
    have hmod_val : ((modValF w_mod F X_L).val + (modValF w_mod F X_R).val) % M_G =
        (tgtModF w_mod tgt_mod F).val := by
      rw [← hmod_sum, ZMod.val_add]
    by_cases hc : M_G ≤ (modValF w_mod F X_L).val + (modValF w_mod F X_R).val
    · have hcb : carry = true := decide_eq_true hc
      simp only [hcb, ↓reduceIte]
      have hsub_lt : (modValF w_mod F X_L).val + (modValF w_mod F X_R).val - M_G < M_G := by omega
      have hsub_mod : ((modValF w_mod F X_L).val + (modValF w_mod F X_R).val) % M_G =
          (modValF w_mod F X_L).val + (modValF w_mod F X_R).val - M_G := by
        rw [Nat.mod_eq_sub_mod hc, Nat.mod_eq_of_lt hsub_lt]
      omega
    · have hcb : carry = false := decide_eq_false hc
      simp only [hcb, Bool.false_eq_true, ↓reduceIte, add_zero]
      have hlt : (modValF w_mod F X_L).val + (modValF w_mod F X_R).val < M_G := by omega
      rw [← hmod_val, Nat.mod_eq_of_lt hlt]
  have hXR_list : X_R ∈ aliasListR w_mod tgt_mod (σ, f, q, rIdx) kStar carry := by
    refine Finset.mem_filter.mpr ⟨hXR_dom, ?_⟩
    dsimp only
    rw [← hhit, Nat.add_mod_mod, add_comm (modValF w_mod F X_R).val, hval_add]
  have hpair : (X_L, X_R) ∈
      aliasMatchPairs w_mod tgt_mod isNonzeroDisc (σ, f, q, rIdx) kStar carry :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hXL_list, hXR_list⟩, hmod_sum,
      hI_alias F X_L X_R hdisj_LR hsymm⟩
  unfold aliasTrialOut
  refine Finset.mem_biUnion.mpr ⟨kStar, Finset.mem_univ _,
    Finset.mem_biUnion.mpr ⟨carry, Finset.mem_univ _,
      Finset.mem_image.mpr ⟨(X_L, X_R), Finset.mem_filter.mpr ⟨hpair, hdisj_LR⟩, hsymm⟩⟩⟩

/-- **Single-Trial Extraction Probability Lower Bound:**
For any `n >= n₀` (from `alias_completeness_threshold`), `M_G <= 2^n`, low half-deficiency of
`w_exact`, `GoodMod` on all `aliasS0 n`-element subsets, and any alias `I` in the modular bin:
`Pr_{tc}[I ∈ aliasTrialOut tc] >= (1 / (6500 * (n + 1)^3)) * 2^{-0.043112 * aliasM n}`. -/
theorem single_trial_extract_prob_ge {M : Type*} [CommMonoid M] [DecidableEq M]
    {M_G n : ℕ} [NeZero M_G] (hn : 20000 ≤ n) (hMG : M_G ≤ 2 ^ n)
    (hEnt : 1 - binEntropy2 ((aliasS0 n : ℝ) / (aliasM n : ℝ)) ≤ 43112 / 1000000)
    (hGap : ((aliasS0 n : ℝ) + 1) * (2 : ℝ) ^ (aliasLq n + 1) ≤
      (2 : ℝ) ^ ((aliasS0 n : ℝ) - (851 / 100000 : ℝ) * (aliasM n : ℝ)))
    (w_exact : Fin n → M) (w_mod : Fin n → ZMod M_G)
    (tgt_mod : ZMod M_G) (isNonzeroDisc : Finset (Fin n) → Finset (Fin n) → Finset (Fin n) → Bool)
    (hlow : permMean (fun σ => monoidDeficiency w_exact (permPrefix (n / 2) σ)) ≤
      (11175 / 1000000 : ℝ) * (n : ℝ))
    (hGoodMod : ∀ S : Finset (Fin n), S.card = aliasS0 n →
      ∀ Y₁ ⊆ S, ∀ Y₂ ⊆ S,
        (∑ i ∈ Y₁, w_mod i = ∑ i ∈ Y₂, w_mod i) → ∏ i ∈ Y₁, w_exact i = ∏ i ∈ Y₂, w_exact i)
    (I : Finset (Fin n)) (hI_mod : ∑ i ∈ I, w_mod i = tgt_mod)
    (hI_alias : ∀ F X_L X_R, Disjoint X_L X_R → symmDiff (X_L ∪ X_R) F = I →
      isNonzeroDisc F X_L X_R = true) :
    (1 / (6500 * ((n : ℝ) + 1) ^ 3)) *
        (2 : ℝ) ^ (-(43112 / 1000000 : ℝ) * (aliasM n : ℝ)) ≤
      unifProb (fun tc : AliasTrialCoin n =>
        I ∈ aliasTrialOut w_mod tgt_mod isNonzeroDisc tc) := by
  classical
  let eSplit : AliasTrialCoin n ≃
      (Equiv.Perm (Fin n) × (Fin n → Bool)) ×
      ({p : ℕ // p ∈ dyadicPrimePool (aliasLq n)} × Fin (dyadicPrimeProd (aliasLq n))) :=
    { toFun := fun tc => ((tc.1, tc.2.1), (tc.2.2.1, tc.2.2.2))
      invFun := fun p => (p.1.1, p.1.2, p.2.1, p.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← unifProb_equiv eSplit.symm (fun tc : AliasTrialCoin n =>
    I ∈ aliasTrialOut w_mod tgt_mod isNonzeroDisc tc)]
  change _ ≤ unifProb (fun p : (Equiv.Perm (Fin n) × (Fin n → Bool)) ×
    ({p : ℕ // p ∈ dyadicPrimePool (aliasLq n)} × Fin (dyadicPrimeProd (aliasLq n))) =>
    I ∈ aliasTrialOut w_mod tgt_mod isNonzeroDisc (p.1.1, p.1.2, p.2.1, p.2.2))
  rw [unifProb_prod (fun (sf : Equiv.Perm (Fin n) × (Fin n → Bool))
    (qr : {p : ℕ // p ∈ dyadicPrimePool (aliasLq n)} × Fin (dyadicPrimeProd (aliasLq n))) =>
    I ∈ aliasTrialOut w_mod tgt_mod isNonzeroDisc (sf.1, sf.2, qr.1, qr.2))]
  let GoodSF : Equiv.Perm (Fin n) × (Fin n → Bool) → Prop := fun sf =>
    let S := symmDiff I (aliasFlipSet sf.2) ∩ aliasMBlk n sf.1
    S.card = aliasS0 n ∧ monoidDeficiency w_exact S ≤ (851 / 100000 : ℝ) * (aliasM n : ℝ)
  have hinner_ge : ∀ sf : Equiv.Perm (Fin n) × (Fin n → Bool),
      (if GoodSF sf then (1 / (26 * (n : ℝ) ^ 2)) else 0) ≤
      unifProb (fun qr : {p : ℕ // p ∈ dyadicPrimePool (aliasLq n)} ×
        Fin (dyadicPrimeProd (aliasLq n)) =>
        I ∈ aliasTrialOut w_mod tgt_mod isNonzeroDisc (sf.1, sf.2, qr.1, qr.2)) := fun sf => by
    by_cases hsf : GoodSF sf
    · simp only [hsf, ↓reduceIte]
      rcases hsf with ⟨hSc, hSd⟩
      obtain ⟨_, D_set, hD_pigeon, hhit_imp⟩ :=
        hit_pigeonhole_slice_mem_aliasTrialOut w_exact w_mod tgt_mod isNonzeroDisc I hI_mod
          hI_alias sf.1 sf.2 hSc (hGoodMod _ hSc)
      have hD_ge : 2 ^ (aliasLq n + 1) ≤ D_set.card := by
        have hsupp_eq : ((monoidSupport w_exact (symmDiff I (aliasFlipSet sf.2) ∩
            aliasMBlk n sf.1)).card : ℝ) =
            (2 : ℝ) ^ ((aliasS0 n : ℝ) -
              monoidDeficiency w_exact (symmDiff I (aliasFlipSet sf.2) ∩ aliasMBlk n sf.1)) := by
          rw [monoidSupport_card_eq_two_rpow, hSc]
        have hsupp_ge : (2 : ℝ) ^ ((aliasS0 n : ℝ) - (851 / 100000 : ℝ) * (aliasM n : ℝ)) ≤
            ((monoidSupport w_exact (symmDiff I (aliasFlipSet sf.2) ∩
              aliasMBlk n sf.1)).card : ℝ) := by
          rw [hsupp_eq]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        have hmul_le : ((aliasS0 n : ℝ) + 1) * (2 : ℝ) ^ (aliasLq n + 1) ≤
            ((aliasS0 n : ℝ) + 1) * (D_set.card : ℝ) := by
          have hpigR : ((monoidSupport w_exact (symmDiff I (aliasFlipSet sf.2) ∩
              aliasMBlk n sf.1)).card : ℝ) ≤ ((aliasS0 n : ℝ) + 1) * (D_set.card : ℝ) := by
            exact_mod_cast hD_pigeon
          exact hGap.trans (hsupp_ge.trans hpigR)
        have hD_R : (2 : ℝ) ^ (aliasLq n + 1) ≤ (D_set.card : ℝ) :=
          le_of_mul_le_mul_left hmul_le (by positivity)
        exact_mod_cast hD_R
      have hLq_n : aliasLq n ≤ n := by
        have h1 := (aliasLq_bounds (by omega : 500 ≤ n)).2
        have h2 := (aliasM_bounds n).2
        have hR : (aliasLq n : ℝ) ≤ (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
        exact_mod_cast hR
      have hpz := mod_prime_bucket_hit_prob_ge (by omega : 1 ≤ n) hMG (aliasLq_ge_14 n) hLq_n
        D_set hD_ge
      exact hpz.trans (unifProb_mono fun qr h => hhit_imp qr.1 qr.2 h)
    · simp only [hsf, ↓reduceIte]
      exact unifProb_nonneg _
  have havg_ge : unifProb GoodSF * (1 / (26 * (n : ℝ) ^ 2)) ≤
      unifAvg (fun sf : Equiv.Perm (Fin n) × (Fin n → Bool) =>
        unifProb (fun qr : {p : ℕ // p ∈ dyadicPrimePool (aliasLq n)} ×
          Fin (dyadicPrimeProd (aliasLq n)) =>
          I ∈ aliasTrialOut w_mod tgt_mod isNonzeroDisc (sf.1, sf.2, qr.1, qr.2))) := by
    have hpull : unifAvg (fun sf => if GoodSF sf then (1 / (26 * (n : ℝ) ^ 2)) else 0) =
        unifProb GoodSF * (1 / (26 * (n : ℝ) ^ 2)) := by
      rw [unifProb_eq_unifAvg GoodSF, mul_comm (unifAvg _), ← unifAvg_mul_left]
      exact congrArg unifAvg (funext fun sf => by split_ifs <;> ring)
    rw [← hpull]
    exact unifAvg_le_of_pointwise hinner_ge
  have hGoodSF_ge : ((Nat.choose (aliasM n) (aliasS0 n) : ℝ) / (2 : ℝ) ^ aliasM n) *
      (4 / 1000 : ℝ) ≤ unifProb GoodSF := by
    have hsm : aliasS0 n ≤ aliasM n := aliasS0_le_aliasM n
    have hmn : aliasM n ≤ n := by have := aliasM_le_half n; omega
    have hsym := symmDiff_inter_mBlk_good_prob_eq hsm hmn I
      (fun S => monoidDeficiency w_exact S ≤ (851 / 100000 : ℝ) * (aliasM n : ℝ))
    have hrew : GoodSF = fun sf =>
        let S := symmDiff I (aliasFlipSet sf.2) ∩ permPrefix (aliasM n) sf.1
        S.card = aliasS0 n ∧ monoidDeficiency w_exact S ≤ (851 / 100000 : ℝ) * (aliasM n : ℝ) := by
      funext sf; simp only [GoodSF, aliasMBlk_def]
    rw [hrew, hsym]
    exact mul_le_mul_of_nonneg_left (perm_s0_deficiency_prob_ge hn w_exact hlow) (by positivity)
  have hch_ge : (1 / ((aliasM n : ℝ) + 1)) *
      (2 : ℝ) ^ (-(43112 / 1000000 : ℝ) * (aliasM n : ℝ)) ≤
      (Nat.choose (aliasM n) (aliasS0 n) : ℝ) / (2 : ℝ) ^ aliasM n := by
    have hm_pos : 0 < aliasM n := aliasM_pos (by omega)
    have hlb := two_rpow_binEntropy2_div_le_choose hm_pos (aliasS0_le_aliasM n)
    have hpow_div : (2 : ℝ) ^ ((aliasM n : ℝ) *
        binEntropy2 ((aliasS0 n : ℝ) / (aliasM n : ℝ))) / (2 : ℝ) ^ aliasM n =
        (2 : ℝ) ^ (-((1 - binEntropy2 ((aliasS0 n : ℝ) / (aliasM n : ℝ))) * (aliasM n : ℝ))) := by
      rw [← Real.rpow_natCast, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    have hexp_ge : (2 : ℝ) ^ (-(43112 / 1000000 : ℝ) * (aliasM n : ℝ)) ≤
        (2 : ℝ) ^ (-((1 - binEntropy2 ((aliasS0 n : ℝ) / (aliasM n : ℝ))) * (aliasM n : ℝ))) := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hm_nn : (0 : ℝ) ≤ (aliasM n : ℝ) := Nat.cast_nonneg _
      nlinarith
    calc
      (1 / ((aliasM n : ℝ) + 1)) * (2 : ℝ) ^ (-(43112 / 1000000 : ℝ) * (aliasM n : ℝ))
          ≤ (1 / ((aliasM n : ℝ) + 1)) *
            ((2 : ℝ) ^ ((aliasM n : ℝ) * binEntropy2 ((aliasS0 n : ℝ) / (aliasM n : ℝ))) /
              (2 : ℝ) ^ aliasM n) := by
              rw [hpow_div]; exact mul_le_mul_of_nonneg_left hexp_ge (by positivity)
      _ = ((2 : ℝ) ^ ((aliasM n : ℝ) * binEntropy2 ((aliasS0 n : ℝ) / (aliasM n : ℝ))) /
            ((aliasM n : ℝ) + 1)) / (2 : ℝ) ^ aliasM n := by ring
      _ ≤ (Nat.choose (aliasM n) (aliasS0 n) : ℝ) / (2 : ℝ) ^ aliasM n :=
            div_le_div_of_nonneg_right hlb (by positivity)
  have hconst_le : 1 / (6500 * ((n : ℝ) + 1) ^ 3) ≤
      (1 / ((aliasM n : ℝ) + 1)) * (4 / 1000 : ℝ) * (1 / (26 * (n : ℝ) ^ 2)) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hm_le_n : (aliasM n : ℝ) + 1 ≤ (n : ℝ) + 1 := by linarith [(aliasM_bounds n).2]
    have h1 : (1 / ((n : ℝ) + 1)) ≤ 1 / ((aliasM n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hm_le_n
    have hprod : 1 / (6500 * ((n : ℝ) + 1) ^ 3) =
        (1 / ((n : ℝ) + 1)) * (4 / 1000 : ℝ) * (1 / (26 * ((n : ℝ) + 1) ^ 2)) := by
      have hn1_ne : (n : ℝ) + 1 ≠ 0 := by linarith
      field_simp [hn1_ne]; ring
    rw [hprod]
    have h3 : 1 / (26 * ((n : ℝ) + 1) ^ 2) ≤ 1 / (26 * (n : ℝ) ^ 2) := by
      have : (26 * (n : ℝ) ^ 2) ≤ 26 * ((n : ℝ) + 1) ^ 2 := by nlinarith
      exact one_div_le_one_div_of_le (by positivity) this
    have h4 : (1 / ((n : ℝ) + 1)) * (4 / 1000 : ℝ) ≤ (1 / ((aliasM n : ℝ) + 1)) * (4 / 1000 : ℝ) :=
      mul_le_mul_of_nonneg_right h1 (by norm_num)
    exact mul_le_mul h4 h3 (by positivity) (by positivity)
  refine le_trans ?_ havg_ge
  calc
    (1 / (6500 * ((n : ℝ) + 1) ^ 3)) * (2 : ℝ) ^ (-(43112 / 1000000 : ℝ) * (aliasM n : ℝ))
        ≤ ((1 / ((aliasM n : ℝ) + 1)) * (4 / 1000 : ℝ) * (1 / (26 * (n : ℝ) ^ 2))) *
          (2 : ℝ) ^ (-(43112 / 1000000 : ℝ) * (aliasM n : ℝ)) :=
          mul_le_mul_of_nonneg_right hconst_le (Real.rpow_nonneg (by norm_num) _)
    _ = ((1 / ((aliasM n : ℝ) + 1)) * (2 : ℝ) ^ (-(43112 / 1000000 : ℝ) * (aliasM n : ℝ))) *
        (4 / 1000 : ℝ) * (1 / (26 * (n : ℝ) ^ 2)) := by ring
    _ ≤ ((Nat.choose (aliasM n) (aliasS0 n) : ℝ) / (2 : ℝ) ^ aliasM n) *
        (4 / 1000 : ℝ) * (1 / (26 * (n : ℝ) ^ 2)) := by
          gcongr
    _ ≤ unifProb GoodSF * (1 / (26 * (n : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right hGoodSF_ge (by positivity)

/-- **Multi-Trial Extraction Miss Bound (`multi_trial_miss_prob_le`):**
Over `T = aliasNumTrials n` independent trials on `AliasCoins n`, the probability that ANY
single alias `I` is missed by ALL `T` trials is at most `exp(-(2 * n + 20))`! -/
theorem multi_trial_miss_prob_le {M : Type*} [CommMonoid M] [DecidableEq M]
    {M_G n : ℕ} [NeZero M_G] (hn : 20000 ≤ n) (hMG : M_G ≤ 2 ^ n)
    (hEnt : 1 - binEntropy2 ((aliasS0 n : ℝ) / (aliasM n : ℝ)) ≤ 43112 / 1000000)
    (hGap : ((aliasS0 n : ℝ) + 1) * (2 : ℝ) ^ (aliasLq n + 1) ≤
      (2 : ℝ) ^ ((aliasS0 n : ℝ) - (851 / 100000 : ℝ) * (aliasM n : ℝ)))
    (w_exact : Fin n → M) (w_mod : Fin n → ZMod M_G)
    (tgt_mod : ZMod M_G) (isNonzeroDisc : Finset (Fin n) → Finset (Fin n) → Finset (Fin n) → Bool)
    (hlow : permMean (fun σ => monoidDeficiency w_exact (permPrefix (n / 2) σ)) ≤
      (11175 / 1000000 : ℝ) * (n : ℝ))
    (hGoodMod : ∀ S : Finset (Fin n), S.card = aliasS0 n →
      ∀ Y₁ ⊆ S, ∀ Y₂ ⊆ S,
        (∑ i ∈ Y₁, w_mod i = ∑ i ∈ Y₂, w_mod i) → ∏ i ∈ Y₁, w_exact i = ∏ i ∈ Y₂, w_exact i)
    (I : Finset (Fin n)) (hI_mod : ∑ i ∈ I, w_mod i = tgt_mod)
    (hI_alias : ∀ F X_L X_R, Disjoint X_L X_R → symmDiff (X_L ∪ X_R) F = I →
      isNonzeroDisc F X_L X_R = true) :
    unifProb (fun ω : AliasCoins n =>
      ∀ t : Fin (aliasNumTrials n), I ∉ aliasTrialOut w_mod tgt_mod isNonzeroDisc (ω t)) ≤
      Real.exp (-(2 * (n : ℝ) + 20)) := by
  have hp := single_trial_extract_prob_ge hn hMG hEnt hGap w_exact w_mod tgt_mod isNonzeroDisc
    hlow hGoodMod I hI_mod hI_alias
  refine (unifProb_forall_pi_exp_le (aliasNumTrials n)
    (fun tc => I ∈ aliasTrialOut w_mod tgt_mod isNonzeroDisc tc) hp).trans ?_
  refine Real.exp_le_exp.mpr ?_
  have hT := aliasNumTrials_ge n
  have hpos_den : (0 : ℝ) < 6500 * ((n : ℝ) + 1) ^ 3 := by positivity
  have hmul_pow : (2 : ℝ) ^ (-(43112 / 1000000 : ℝ) * (aliasM n : ℝ)) *
      (2 : ℝ) ^ ((43112 / 1000000 : ℝ) * (aliasM n : ℝ)) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    have : -(43112 / 1000000 : ℝ) * (aliasM n : ℝ) +
        (43112 / 1000000 : ℝ) * (aliasM n : ℝ) = 0 := by ring
    rw [this, Real.rpow_zero]
  have hprod_ge : 2 * (n : ℝ) + 20 ≤
      (1 / (6500 * ((n : ℝ) + 1) ^ 3)) *
        (2 : ℝ) ^ (-(43112 / 1000000 : ℝ) * (aliasM n : ℝ)) * (aliasNumTrials n : ℝ) := by
    calc
      2 * (n : ℝ) + 20
          = (1 / (6500 * ((n : ℝ) + 1) ^ 3)) *
            ((2 : ℝ) ^ (-(43112 / 1000000 : ℝ) * (aliasM n : ℝ)) *
              (2 : ℝ) ^ ((43112 / 1000000 : ℝ) * (aliasM n : ℝ))) *
            (6500 * ((n : ℝ) + 1) ^ 3 * (2 * (n : ℝ) + 20)) := by
              rw [hmul_pow, mul_one]; field_simp [hpos_den.ne']
      _ = (1 / (6500 * ((n : ℝ) + 1) ^ 3)) *
            (2 : ℝ) ^ (-(43112 / 1000000 : ℝ) * (aliasM n : ℝ)) *
            (6500 * ((n : ℝ) + 1) ^ 3 * (2 * (n : ℝ) + 20) *
              (2 : ℝ) ^ ((43112 / 1000000 : ℝ) * (aliasM n : ℝ))) := by ring
      _ ≤ (1 / (6500 * ((n : ℝ) + 1) ^ 3)) *
            (2 : ℝ) ^ (-(43112 / 1000000 : ℝ) * (aliasM n : ℝ)) * (aliasNumTrials n : ℝ) := by
              gcongr
  linarith

end Papers.subset_sum_product_0488
