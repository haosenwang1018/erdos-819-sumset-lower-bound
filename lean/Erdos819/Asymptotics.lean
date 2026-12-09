module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Prime.Infinite
public import Erdos819.RuzsaSidon
public import Erdos819.OverlapLemma

open scoped Pointwise
open Finset

@[expose] public section

namespace Erdos819

/-- Standard prime-gap corollary of the Prime Number Theorem: for every `δ > 0`, every
sufficiently large `X` admits a prime `p` with `(1 - δ) * X ≤ p ≤ X`. -/
def PrimeGapHypothesis : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    ∃ p : ℕ, Nat.Prime p ∧ (1 - δ) * (X : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) ≤ (X : ℝ)

/-- **Exact Finite Prime Bound:**
For every prime `p ≥ 3`, setting `M = p * (p - 1)` and `k = p - 1`, and for every `N : ℕ`
such that `2 * M + 4 ≤ N`, `k ≤ Nat.sqrt N`, and `2 * ((Nat.sqrt N - k) / 2) ≤ M`,
there exists `A ⊆ Icc 1 N` with `A.card = Nat.sqrt N` satisfying the exact integer lower bound
(stated in `ℝ` for convenience):
`|(A + A) ∩ Icc 1 N| ≥ (k² + 3*k₀*k - 2*k₀²) / 2 - 4*k₀ - 2*k₀*(k₀ + 1)/(k + 1)`. -/
theorem erdos_819_prime_bound (p N : ℕ) (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (hMN : 2 * (p * (p - 1)) + 4 ≤ N)
    (hk_le : p - 1 ≤ Nat.sqrt N)
    (hk0_le : 2 * ((Nat.sqrt N - (p - 1)) / 2) ≤ p * (p - 1)) :
    let k : ℕ := p - 1
    let k₀ : ℕ := (Nat.sqrt N - k) / 2
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ A.card = Nat.sqrt N ∧
      ((k : ℝ) ^ 2 + 3 * (k₀ : ℝ) * (k : ℝ) - 2 * (k₀ : ℝ) ^ 2) / 2
        - 4 * (k₀ : ℝ) - 2 * (k₀ : ℝ) * ((k₀ : ℝ) + 1) / ((k : ℝ) + 1)
      ≤ (((A + A) ∩ Finset.Icc 1 N).card : ℝ) := by
  intro k k₀
  set M := p * (p - 1)
  have hk_pos_nat : 0 < k := by omega
  have hp_eq_k : p = k + 1 := by omega
  have hM_eq : M = k * (k + 1) := by
    change p * k = k * (k + 1)
    rw [hp_eq_k]; ring
  have hM_pos : 0 < M := by rw [hM_eq]; positivity
  have : NeZero M := ⟨Nat.ne_of_gt hM_pos⟩
  obtain ⟨S₀, hS₀_card, hS₀_sidon⟩ := exists_ruzsa_sidon_mod p hp
  let U (r : ZMod M) : Finset ℕ := shiftedSet S₀ r + shiftedSet S₀ r
  let V0 (r : ZMod M) : Finset ℕ :=
    (Finset.Icc 1 k₀).biUnion (fun t => (shiftedSet S₀ r).image (· + t) \ U r)
  let V1 (r : ZMod M) : Finset ℕ :=
    (Finset.Icc 1 k₀).biUnion (fun t => (shiftedSet S₀ r).image (· + (M - t)) \ U r)
  let hit1 (r : ZMod M) (t : ℕ) : ℕ :=
    ((shiftedSet S₀ r).image (· + t) ∩ U r).card
  let hit2 (r : ZMod M) (t : ℕ) : ℕ :=
    ((shiftedSet S₀ r).image (· + (M - t)) ∩ U r).card
  have hpoint : ∀ r : ZMod M,
      k * (k + 1) + 4 * k₀ * k ≤
      2 * (U r ∪ V0 r ∪ V1 r).card +
      2 * (∑ t ∈ Finset.Icc 1 k₀, (hit1 r t + hit2 r t)) +
      2 * k₀ * (k₀ - 1) + 4 * k₀ := by
    intro r
    have hSr_card : (shiftedSet S₀ r).card = k := by
      rw [shiftedSet_card, hS₀_card]
    have hSr_sidon := shiftedSet_sidon_nat hS₀_sidon r
    have hU : k * (k + 1) ≤ 2 * (U r).card := by
      rw [← hSr_card]
      exact two_mul_card_sumset_sidon hSr_sidon
    have hdisj_U : Disjoint (U r) (V0 r ∪ V1 r) := by
      rw [Finset.disjoint_left]
      intro x hxU hxV
      simp only [Finset.mem_union, V0, V1, Finset.mem_biUnion, Finset.mem_sdiff] at hxV
      rcases hxV with ⟨_, _, _, hnot⟩ | ⟨_, _, _, hnot⟩ <;> exact hnot hxU
    have hcard_union : (U r ∪ V0 r ∪ V1 r).card + (V0 r ∩ V1 r).card =
        (U r).card + (V0 r).card + (V1 r).card := by
      rw [Finset.union_assoc, Finset.card_union_of_disjoint hdisj_U]
      have := Finset.card_union_add_card_inter (V0 r) (V1 r)
      omega
    have hinter_V : (V0 r ∩ V1 r).card ≤ 2 * k₀ := by
      have hsub : V0 r ∩ V1 r ⊆ Finset.Icc (M - k₀) (M - 1 + k₀) := by
        intro x hx
        simp only [Finset.mem_inter, V0, V1, Finset.mem_biUnion, Finset.mem_sdiff,
          Finset.mem_image, Finset.mem_Icc] at hx ⊢
        rcases hx with ⟨⟨t₁, ⟨ht1a, ht1b⟩, ⟨a₁, ha₁, rfl⟩, _⟩, ⟨t₂, ⟨ht2a, ht2b⟩, ⟨a₂, ha₂, h12⟩, _⟩⟩
        have hlt1 := shiftedSet_lt S₀ r a₁ ha₁
        have hlt2 := shiftedSet_lt S₀ r a₂ ha₂
        omega
      calc (V0 r ∩ V1 r).card
          ≤ (Finset.Icc (M - k₀) (M - 1 + k₀)).card := Finset.card_le_card hsub
        _ = (M - 1 + k₀) + 1 - (M - k₀) := Nat.card_Icc _ _
        _ ≤ 2 * k₀ := by omega
    have hmul2 : 2 * k₀ * k = 2 * (k₀ * k) := by ring
    have hmul4 : 4 * k₀ * k = 2 * (2 * k₀ * k) := by ring
    have hmul_sub : 2 * k₀ * (k₀ - 1) = 2 * (k₀ * (k₀ - 1)) := by ring
    have hV0 : 2 * k₀ * k ≤ 2 * (V0 r).card + 2 * (∑ t ∈ Finset.Icc 1 k₀, hit1 r t) + k₀ * (k₀ - 1) := by
      let F0 (t : ℕ) : Finset ℕ := (shiftedSet S₀ r).image (· + t) \ U r
      have hbonf := bonferroni_biUnion F0 k₀
      have hsum_F0 : ∑ t ∈ Finset.Icc 1 k₀, ((F0 t).card + hit1 r t) = k₀ * k := by
        have h1 : ∀ t ∈ Finset.Icc 1 k₀, (F0 t).card + hit1 r t = k := by
          intro t _
          simp only [F0, hit1]
          rw [Finset.card_sdiff_add_card_inter, Finset.card_image_of_injective _ (add_left_injective t), hSr_card]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Icc]
        simp
      have hpair : ∑ t ∈ Finset.Icc 1 k₀, ∑ t' ∈ Finset.Icc (t + 1) k₀, (F0 t ∩ F0 t').card ≤
          ∑ t ∈ Finset.Icc 1 k₀, ∑ _t' ∈ Finset.Icc (t + 1) k₀, (1 : ℕ) := by
        apply Finset.sum_le_sum; intro t _
        apply Finset.sum_le_sum; intro t' ht'
        have htt' : t < t' := by simp only [Finset.mem_Icc] at ht'; omega
        calc (F0 t ∩ F0 t').card
            ≤ ((shiftedSet S₀ r).image (· + t) ∩ (shiftedSet S₀ r).image (· + t')).card := by
              apply Finset.card_le_card
              exact Finset.inter_subset_inter Finset.sdiff_subset Finset.sdiff_subset
          _ ≤ 1 := card_translate_inter_le_one hSr_sidon htt'
      have h2pair := two_mul_sum_Icc_lt k₀
      rw [Finset.sum_add_distrib] at hsum_F0
      have hV0_eq : (Finset.Icc 1 k₀).biUnion F0 = V0 r := rfl
      rw [hV0_eq] at hbonf
      omega
    have hV1 : 2 * k₀ * k ≤ 2 * (V1 r).card + 2 * (∑ t ∈ Finset.Icc 1 k₀, hit2 r t) + k₀ * (k₀ - 1) := by
      let F1 (t : ℕ) : Finset ℕ := (shiftedSet S₀ r).image (· + (M - t)) \ U r
      have hbonf := bonferroni_biUnion F1 k₀
      have hsum_F1 : ∑ t ∈ Finset.Icc 1 k₀, ((F1 t).card + hit2 r t) = k₀ * k := by
        have h1 : ∀ t ∈ Finset.Icc 1 k₀, (F1 t).card + hit2 r t = k := by
          intro t _
          simp only [F1, hit2]
          rw [Finset.card_sdiff_add_card_inter, Finset.card_image_of_injective _ (add_left_injective (M - t)), hSr_card]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Icc]
        simp
      have hpair : ∑ t ∈ Finset.Icc 1 k₀, ∑ t' ∈ Finset.Icc (t + 1) k₀, (F1 t ∩ F1 t').card ≤
          ∑ t ∈ Finset.Icc 1 k₀, ∑ _t' ∈ Finset.Icc (t + 1) k₀, (1 : ℕ) := by
        apply Finset.sum_le_sum; intro t ht
        apply Finset.sum_le_sum; intro t' ht'
        simp only [Finset.mem_Icc] at ht ht'
        have htt' : M - t' < M - t := by omega
        calc (F1 t ∩ F1 t').card
            ≤ ((shiftedSet S₀ r).image (· + (M - t')) ∩ (shiftedSet S₀ r).image (· + (M - t))).card := by
              apply Finset.card_le_card
              rw [Finset.inter_comm]
              exact Finset.inter_subset_inter Finset.sdiff_subset Finset.sdiff_subset
          _ ≤ 1 := card_translate_inter_le_one hSr_sidon htt'
      have h2pair := two_mul_sum_Icc_lt k₀
      rw [Finset.sum_add_distrib] at hsum_F1
      have hV1_eq : (Finset.Icc 1 k₀).biUnion F1 = V1 r := rfl
      rw [hV1_eq] at hbonf
      omega
    rw [Finset.sum_add_distrib]
    omega
  have hsum_over_r :
      M * (k * (k + 1) + 4 * k₀ * k) ≤
      (∑ r : ZMod M, 2 * (U r ∪ V0 r ∪ V1 r).card) +
      (k₀ * (k ^ 3 + 4 * k ^ 2) + 4 * k * k₀ * (k₀ + 1)) +
      M * (2 * k₀ * (k₀ - 1) + 4 * k₀) := by
    have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset (ZMod M))) (fun r _ => hpoint r)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul] at h1
    have hoverlap :
        ∑ r : ZMod M, 2 * ∑ t ∈ Finset.Icc 1 k₀, (hit1 r t + hit2 r t) ≤
        k₀ * (k ^ 3 + 4 * k ^ 2) + 4 * k * k₀ * (k₀ + 1) := by
      rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
      calc ∑ t ∈ Finset.Icc 1 k₀, 2 * ∑ r : ZMod M, (hit1 r t + hit2 r t)
          ≤ ∑ t ∈ Finset.Icc 1 k₀, (k ^ 3 + 4 * k ^ 2 + 8 * k * t) := by
            apply Finset.sum_le_sum
            intro t ht
            simp only [Finset.mem_Icc] at ht
            have := sum_cyclic_overlap_le hS₀_sidon ht.1 (by omega : 2 * t ≤ M)
            simpa [hS₀_card, hit1, hit2, U] using this
        _ = (∑ _t ∈ Finset.Icc 1 k₀, (k ^ 3 + 4 * k ^ 2)) +
            ∑ t ∈ Finset.Icc 1 k₀, (8 * k) * t := by
            rw [Finset.sum_add_distrib]
        _ = k₀ * (k ^ 3 + 4 * k ^ 2) + 4 * k * k₀ * (k₀ + 1) := by
            have hsum_t : 2 * ∑ t ∈ Finset.Icc 1 k₀, t = k₀ * (k₀ + 1) := by
              clear h1
              induction k₀ with
              | zero => simp
              | succ m ih =>
                have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
                  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                rw [hIcc, Finset.sum_insert (by simp), mul_add, ih]; ring
            rw [Finset.sum_const, Nat.card_Icc, ← Finset.mul_sum]
            simp only [Nat.add_sub_cancel, smul_eq_mul]
            have : (8 * k) * ∑ t ∈ Finset.Icc 1 k₀, t = 4 * k * (2 * ∑ t ∈ Finset.Icc 1 k₀, t) := by ring
            rw [this, hsum_t]; ring
    have hdist : M * (2 * k₀ * (k₀ - 1)) + M * (4 * k₀) = M * (2 * k₀ * (k₀ - 1) + 4 * k₀) := by ring
    have hdist_lhs : M * (k * (k + 1)) + M * (4 * k₀ * k) = M * (k * (k + 1) + 4 * k₀ * k) := by ring
    have hhit_eq : (∑ r : ZMod M, 2 * (∑ t ∈ Finset.Icc 1 k₀, hit1 r t + ∑ t ∈ Finset.Icc 1 k₀, hit2 r t)) =
        ∑ r : ZMod M, 2 * ∑ t ∈ Finset.Icc 1 k₀, (hit1 r t + hit2 r t) := by
      simp_rw [← Finset.sum_add_distrib]
    omega
  have hexists_r : ∃ r : ZMod M,
      M * (k * (k + 1) + 4 * k₀ * k) ≤
      M * (2 * (U r ∪ V0 r ∪ V1 r).card) +
      (k₀ * (k ^ 3 + 4 * k ^ 2) + 4 * k * k₀ * (k₀ + 1)) +
      M * (2 * k₀ * (k₀ - 1) + 4 * k₀) := by
    have hne : (Finset.univ : Finset (ZMod M)).Nonempty := Finset.univ_nonempty
    obtain ⟨r, _, hr_max⟩ := Finset.exists_max_image Finset.univ (fun r => 2 * (U r ∪ V0 r ∪ V1 r).card) hne
    refine ⟨r, ?_⟩
    have hsum_le : ∑ r' : ZMod M, 2 * (U r' ∪ V0 r' ∪ V1 r').card ≤
        M * (2 * (U r ∪ V0 r ∪ V1 r).card) := by
      calc ∑ r' : ZMod M, 2 * (U r' ∪ V0 r' ∪ V1 r').card
          ≤ ∑ _r' : ZMod M, 2 * (U r ∪ V0 r ∪ V1 r).card :=
            Finset.sum_le_sum (fun r' _ => hr_max r' (Finset.mem_univ r'))
        _ = M * (2 * (U r ∪ V0 r ∪ V1 r).card) := by
            rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
    omega
  rcases hexists_r with ⟨r, hr⟩
  let T₀ : Finset ℕ := Finset.Icc 1 k₀
  let T₁ : Finset ℕ := (Finset.Icc 1 k₀).image (fun t => M - t)
  let B : Finset ℕ := shiftedSet S₀ r ∪ T₀ ∪ T₁
  let A' : Finset ℕ := B.image (· + 1)
  have hB_lt : ∀ x ∈ B, x < M := by
    intro x hx
    simp only [B, Finset.mem_union, T₀, T₁, Finset.mem_Icc, Finset.mem_image] at hx
    rcases hx with (hS | ⟨_, hk⟩) | ⟨t, ⟨ht1, _⟩, rfl⟩
    · exact shiftedSet_lt S₀ r x hS
    · omega
    · omega
  have hA'_sub : A' ⊆ Finset.Icc 1 N := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
    have hlt := hB_lt b hb
    simp only [Finset.mem_Icc]
    omega
  have hA'_card : A'.card ≤ Nat.sqrt N := by
    calc A'.card
        ≤ B.card := Finset.card_image_le
      _ ≤ (shiftedSet S₀ r).card + T₀.card + T₁.card := by
            have h1 := Finset.card_union_le (shiftedSet S₀ r ∪ T₀) T₁
            have h2 := Finset.card_union_le (shiftedSet S₀ r) T₀
            dsimp only [B]; omega
      _ ≤ k + k₀ + k₀ := by
            have h1 : (shiftedSet S₀ r).card = k := by rw [shiftedSet_card, hS₀_card]
            have h2 : T₀.card = k₀ := by simp [T₀, Nat.card_Icc]
            have h3 : T₁.card ≤ k₀ := Finset.card_image_le.trans (by simp [Nat.card_Icc])
            omega
      _ ≤ Nat.sqrt N := by omega
  have hsqrt_le_N : Nat.sqrt N ≤ (Finset.Icc 1 N).card := by
    simp only [Nat.card_Icc, Nat.add_sub_cancel]
    exact Nat.sqrt_le_self N
  have hrest_card : Nat.sqrt N - A'.card ≤ (Finset.Icc 1 N \ A').card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hA'_sub]
    omega
  obtain ⟨E, hE_sub, hE_card⟩ := Finset.exists_subset_card_eq hrest_card
  let A : Finset ℕ := A' ∪ E
  have hdisj_AE : Disjoint A' E := by
    rw [Finset.disjoint_right]
    intro x hxE hxA'
    exact (Finset.mem_sdiff.mp (hE_sub hxE)).2 hxA'
  have hA_sub : A ⊆ Finset.Icc 1 N :=
    Finset.union_subset hA'_sub (hE_sub.trans Finset.sdiff_subset)
  have hA_card : A.card = Nat.sqrt N := by
    rw [Finset.card_union_of_disjoint hdisj_AE, hE_card]
    omega
  have hsum_card : (U r ∪ V0 r ∪ V1 r).card ≤ ((A + A) ∩ Finset.Icc 1 N).card := by
    have hUV_sub : U r ∪ V0 r ∪ V1 r ⊆ B + B := by
      intro x hx
      simp only [Finset.mem_union, U, V0, V1, Finset.mem_add, Finset.mem_biUnion,
        Finset.mem_sdiff, Finset.mem_image] at hx
      rcases hx with (⟨a, ha, b, hb, rfl⟩ | ⟨t, ht, ⟨a, ha, rfl⟩, _⟩) | ⟨t, ht, ⟨a, ha, rfl⟩, _⟩
      · exact Finset.add_mem_add
          (Finset.mem_union_left _ (Finset.mem_union_left _ ha))
          (Finset.mem_union_left _ (Finset.mem_union_left _ hb))
      · exact Finset.add_mem_add
          (Finset.mem_union_left _ (Finset.mem_union_left _ ha))
          (Finset.mem_union_left _ (Finset.mem_union_right _ ht))
      · exact Finset.add_mem_add
          (Finset.mem_union_left _ (Finset.mem_union_left _ ha))
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, ht, rfl⟩))
    have himg_sub : (B + B).image (· + 2) ⊆ (A + A) ∩ Finset.Icc 1 N := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      rcases Finset.mem_add.mp hy with ⟨b₁, hb₁, b₂, hb₂, rfl⟩
      refine Finset.mem_inter.mpr ⟨?_, ?_⟩
      · have h1 : b₁ + 1 ∈ A := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨b₁, hb₁, rfl⟩)
        have h2 : b₂ + 1 ∈ A := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨b₂, hb₂, rfl⟩)
        have heq : (b₁ + 1) + (b₂ + 1) = (b₁ + b₂) + 2 := by ring
        rw [← heq]
        exact Finset.add_mem_add h1 h2
      · have h1 := hB_lt b₁ hb₁
        have h2 := hB_lt b₂ hb₂
        simp only [Finset.mem_Icc]
        omega
    calc (U r ∪ V0 r ∪ V1 r).card
        ≤ (B + B).card := Finset.card_le_card hUV_sub
      _ = ((B + B).image (· + 2)).card := (Finset.card_image_of_injective _ (add_left_injective 2)).symm
      _ ≤ ((A + A) ∩ Finset.Icc 1 N).card := Finset.card_le_card himg_sub
  refine ⟨A, hA_sub, hA_card, ?_⟩
  have hr' : M * (k * (k + 1) + 4 * k₀ * k) ≤
      M * (2 * ((A + A) ∩ Finset.Icc 1 N).card) +
      (k₀ * (k ^ 3 + 4 * k ^ 2) + 4 * k * k₀ * (k₀ + 1)) +
      M * (2 * k₀ * (k₀ - 1) + 4 * k₀) := by
    have : M * (2 * (U r ∪ V0 r ∪ V1 r).card) ≤ M * (2 * ((A + A) ∩ Finset.Icc 1 N).card) := by
      gcongr
    omega
  have hrR : ((M : ℝ) * ((k : ℝ) * ((k : ℝ) + 1) + 4 * (k₀ : ℝ) * (k : ℝ))) ≤
      (M : ℝ) * (2 * (((A + A) ∩ Finset.Icc 1 N).card : ℝ)) +
      ((k₀ : ℝ) * ((k : ℝ) ^ 3 + 4 * (k : ℝ) ^ 2) + 4 * (k : ℝ) * (k₀ : ℝ) * ((k₀ : ℝ) + 1)) +
      (M : ℝ) * (2 * (k₀ : ℝ) * (k₀ : ℝ) + 4 * (k₀ : ℝ)) := by
    have hnat : M * (k * (k + 1) + 4 * k₀ * k) ≤
        M * (2 * ((A + A) ∩ Finset.Icc 1 N).card) +
        (k₀ * (k ^ 3 + 4 * k ^ 2) + 4 * k * k₀ * (k₀ + 1)) +
        M * (2 * k₀ * k₀ + 4 * k₀) := by
      have : k₀ - 1 ≤ k₀ := Nat.sub_le k₀ 1
      have : 2 * k₀ * (k₀ - 1) ≤ 2 * k₀ * k₀ := Nat.mul_le_mul_left _ this
      have : M * (2 * k₀ * (k₀ - 1) + 4 * k₀) ≤ M * (2 * k₀ * k₀ + 4 * k₀) := by gcongr
      omega
    exact_mod_cast hnat
  have hMR : (M : ℝ) = (k : ℝ) * ((k : ℝ) + 1) := by exact_mod_cast hM_eq
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos_nat
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  rw [hMR] at hrR
  have hgoal_mul :
      (((k : ℝ) ^ 2 + 3 * (k₀ : ℝ) * (k : ℝ) - 2 * (k₀ : ℝ) ^ 2) / 2
        - 4 * (k₀ : ℝ) - 2 * (k₀ : ℝ) * ((k₀ : ℝ) + 1) / ((k : ℝ) + 1)) * (2 * ((k : ℝ) * ((k : ℝ) + 1))) ≤
      (((A + A) ∩ Finset.Icc 1 N).card : ℝ) * (2 * ((k : ℝ) * ((k : ℝ) + 1))) := by
    have hne : (k : ℝ) + 1 ≠ 0 := ne_of_gt hk1_pos
    field_simp [hne]
    nlinarith [hrR, hk_pos, hk1_pos]
  have h2M_pos : (0 : ℝ) < 2 * ((k : ℝ) * ((k : ℝ) + 1)) := by positivity
  exact le_of_mul_le_mul_right hgoal_mul h2M_pos

/-- **Unconditional Main Theorem (Erdős Problem #819, `limsup`):**
For every `ε > 0` and every `N₀ : ℕ`, there exist `N ≥ N₀` and `A ⊆ {1, ..., N}` with
`A.card = Nat.sqrt N` such that `|((A + A) ∩ {1, ..., N})| ≥ ((5√2 - 4)/8 - ε) * N`. -/
theorem erdos_819_limsup :
    ∀ ε : ℝ, 0 < ε → ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧
      ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ A.card = Nat.sqrt N ∧
        ((5 * Real.sqrt 2 - 4) / 8 - ε) * (N : ℝ) ≤
          (((A + A) ∩ Finset.Icc 1 N).card : ℝ) := by
  intro ε hε N₀
  let P₀ : ℕ := max (max N₀ 100) (Nat.ceil (100 / ε) + 100)
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes P₀
  have hp100 : 100 ≤ p := le_trans (le_trans (le_max_right N₀ 100) (le_max_left _ _)) hp_ge
  have hp3 : 3 ≤ p := by omega
  have hp_eps : 100 / ε ≤ (p : ℝ) := by
    have h1 : Nat.ceil (100 / ε) ≤ p := by
      have : Nat.ceil (100 / ε) + 100 ≤ p := le_trans (le_max_right _ _) hp_ge
      omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  set k : ℕ := p - 1
  have hp_eq : p = k + 1 := by omega
  let N : ℕ := 2 * (p * (p - 1)) + 4
  have hN_ge : N₀ ≤ N := by
    have h1 : N₀ ≤ p := le_trans (le_trans (le_max_left N₀ 100) (le_max_left _ _)) hp_ge
    change N₀ ≤ 2 * (p * k) + 4
    nlinarith [hp_eq]
  have hk_le : p - 1 ≤ Nat.sqrt N := by
    rw [Nat.le_sqrt]
    change k * k ≤ 2 * (p * k) + 4
    nlinarith [hp_eq]
  have hk0_le : 2 * ((Nat.sqrt N - (p - 1)) / 2) ≤ p * (p - 1) := by
    have hsq : Nat.sqrt N < 2 * p := by
      rw [Nat.sqrt_lt']
      change 2 * (p * k) + 4 < (2 * p) ^ 2
      nlinarith [hp_eq]
    have hpk : 2 * p ≤ p * k := by nlinarith [hp_eq]
    change 2 * ((Nat.sqrt N - k) / 2) ≤ p * k
    omega
  obtain ⟨A, hA_sub, hA_card, hbound⟩ := erdos_819_prime_bound p N hp_prime hp3 le_rfl hk_le hk0_le
  refine ⟨N, hN_ge, A, hA_sub, hA_card, ?_⟩
  set k₀ : ℕ := (Nat.sqrt N - k) / 2
  have hpR : (100 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp100
  have hkR : (k : ℝ) = (p : ℝ) - 1 := by
    have : (p : ℝ) = (k : ℝ) + 1 := by exact_mod_cast hp_eq
    linarith
  have hNR : (N : ℝ) = 2 * ((p : ℝ) * ((p : ℝ) - 1)) + 4 := by
    have hnat : (N : ℝ) = 2 * ((p : ℝ) * (k : ℝ)) + 4 := by
      change ((2 * (p * k) + 4 : ℕ) : ℝ) = _
      push_cast; ring
    rw [hnat, hkR]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq2_lo : (1.41 : ℝ) ≤ Real.sqrt 2 := by
    have := Real.sqrt_le_sqrt (show (1.41 : ℝ) ^ 2 ≤ 2 by norm_num)
    rwa [Real.sqrt_sq (by norm_num)] at this
  have hsq2_hi : Real.sqrt 2 ≤ (1.42 : ℝ) := by
    have := Real.sqrt_le_sqrt (show (2 : ℝ) ≤ (1.42 : ℝ) ^ 2 by norm_num)
    rwa [Real.sqrt_sq (by norm_num)] at this
  have hsqN_lo : Real.sqrt (N : ℝ) - 1 ≤ (Nat.sqrt N : ℝ) := by
    have h1 : (N : ℝ) < ((Nat.sqrt N : ℝ) + 1) ^ 2 := by
      have hlt : N < (Nat.sqrt N + 1) * (Nat.sqrt N + 1) := Nat.lt_succ_sqrt N
      have hcast : (N : ℝ) < ((Nat.sqrt N + 1) * (Nat.sqrt N + 1) : ℕ) := by exact_mod_cast hlt
      push_cast at hcast; linarith [sq ((Nat.sqrt N : ℝ) + 1)]
    have h2 : Real.sqrt (N : ℝ) ≤ (Nat.sqrt N : ℝ) + 1 := by
      have := Real.sqrt_le_sqrt (le_of_lt h1)
      rwa [Real.sqrt_sq (by positivity)] at this
    linarith
  have hsqN_hi : (Nat.sqrt N : ℝ) ≤ Real.sqrt (N : ℝ) := by
    have h1 : ((Nat.sqrt N : ℝ)) ^ 2 ≤ (N : ℝ) := by
      have hle : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
      have hcast : ((Nat.sqrt N * Nat.sqrt N : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hle
      push_cast at hcast; linarith [sq (Nat.sqrt N : ℝ)]
    have := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by positivity)] at this
  have hsqN_p_lo : Real.sqrt 2 * ((p : ℝ) - 1) ≤ Real.sqrt (N : ℝ) := by
    have h1 : (Real.sqrt 2 * ((p : ℝ) - 1)) ^ 2 ≤ (N : ℝ) := by
      rw [mul_pow, hsq2, hNR]; nlinarith
    have := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by nlinarith)] at this
  have hsqN_p_hi : Real.sqrt (N : ℝ) ≤ Real.sqrt 2 * (p : ℝ) := by
    have h1 : (N : ℝ) ≤ (Real.sqrt 2 * (p : ℝ)) ^ 2 := by
      rw [mul_pow, hsq2, hNR]; nlinarith
    have := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by nlinarith)] at this
  have hk0_lo : (Real.sqrt 2 - 1) / 2 * (p : ℝ) - 3 ≤ (k₀ : ℝ) := by
    have hdiv : Nat.sqrt N - k ≤ 2 * k₀ + 1 := by omega
    have hcast : ((Nat.sqrt N - k : ℕ) : ℝ) ≤ (2 * k₀ + 1 : ℕ) := by exact_mod_cast hdiv
    rw [Nat.cast_sub hk_le] at hcast
    push_cast at hcast
    linarith [hsqN_lo, hsqN_p_lo, hkR, hsq2_hi]
  have hk0_hi : (k₀ : ℝ) ≤ (Real.sqrt 2 - 1) / 2 * (p : ℝ) + 1 := by
    have hdiv : 2 * k₀ ≤ Nat.sqrt N - k := by omega
    have hcast : ((2 * k₀ : ℕ) : ℝ) ≤ ((Nat.sqrt N - k : ℕ) : ℝ) := by exact_mod_cast hdiv
    rw [Nat.cast_sub hk_le] at hcast
    push_cast at hcast
    linarith [hsqN_hi, hsqN_p_hi, hkR]
  have hk0_nonneg : (0 : ℝ) ≤ (k₀ : ℝ) := Nat.cast_nonneg k₀
  have hsq2p_lo : 1.41 * (p : ℝ) ≤ Real.sqrt 2 * (p : ℝ) :=
    mul_le_mul_of_nonneg_right hsq2_lo (by linarith [hpR])
  have hsq2p_hi : Real.sqrt 2 * (p : ℝ) ≤ 1.42 * (p : ℝ) :=
    mul_le_mul_of_nonneg_right hsq2_hi (by linarith [hpR])
  have hk0_ub : (k₀ : ℝ) ≤ 0.3 * (p : ℝ) := by linarith [hk0_hi, hsq2p_hi, hpR]
  have herr_div : 2 * (k₀ : ℝ) * ((k₀ : ℝ) + 1) / ((k : ℝ) + 1) ≤ 2 * (p : ℝ) := by
    have hk1_eq : (k : ℝ) + 1 = (p : ℝ) := by linarith [hkR]
    rw [hk1_eq, div_le_iff₀ (by linarith [hpR])]
    have h1 : (k₀ : ℝ) + 1 ≤ (p : ℝ) := by linarith [hk0_ub, hpR]
    have h2 : 2 * (k₀ : ℝ) ≤ 2 * (p : ℝ) := by linarith [hk0_ub, hpR]
    exact mul_le_mul h2 h1 (by positivity) (by linarith [hpR])
  have hεp : 100 ≤ ε * (p : ℝ) := by
    have := (div_le_iff₀ hε).mp hp_eps
    linarith
  set y : ℝ := (Real.sqrt 2 - 1) / 2 * (p : ℝ)
  have hy_val : ((p : ℝ) ^ 2 + 3 * y * (p : ℝ) - 2 * y ^ 2) / 2 =
      (5 * Real.sqrt 2 - 4) / 4 * (p : ℝ) ^ 2 := by
    simp only [y]
    have : Real.sqrt 2 ^ 2 = 2 := hsq2
    ring_nf; rw [this]; ring
  have hy_lo : 0.2 * (p : ℝ) ≤ y := by simp only [y]; linarith [hsq2p_lo]
  have hy_hi : y ≤ 0.22 * (p : ℝ) := by simp only [y]; linarith [hsq2p_hi]
  have hdiff_k0 : ((k : ℝ) ^ 2 + 3 * (k₀ : ℝ) * (k : ℝ) - 2 * (k₀ : ℝ) ^ 2) / 2 ≥
      ((p : ℝ) ^ 2 + 3 * y * (p : ℝ) - 2 * y ^ 2) / 2 - 15 * (p : ℝ) := by
    have h1 : y - 3 ≤ (k₀ : ℝ) := hk0_lo
    have h2 : (k₀ : ℝ) ≤ y + 1 := hk0_hi
    have h3 : (k : ℝ) ^ 2 = (p : ℝ) ^ 2 - 2 * (p : ℝ) + 1 := by rw [hkR]; ring
    have h4 : 3 * (k₀ : ℝ) * (k : ℝ) ≥ 3 * y * (p : ℝ) - 12 * (p : ℝ) := by
      have ha : 3 * (y - 3) * ((p : ℝ) - 1) ≤ 3 * (k₀ : ℝ) * (k : ℝ) := by
        rw [hkR]
        exact mul_le_mul (by linarith [h1]) (le_refl _) (by linarith [hpR]) (by linarith [hy_lo, hpR])
      linarith [ha, hy_hi, hpR]
    have h5 : 2 * (k₀ : ℝ) ^ 2 ≤ 2 * y ^ 2 + 2 * (p : ℝ) := by
      have ha : (k₀ : ℝ) ^ 2 ≤ (y + 1) ^ 2 := by
        have hmul : (k₀ : ℝ) * (k₀ : ℝ) ≤ (y + 1) * (y + 1) :=
          mul_le_mul h2 h2 hk0_nonneg (by linarith only [hy_lo, hpR])
        linarith only [hmul, sq (k₀ : ℝ), sq (y + 1)]
      have hexp : (y + 1) ^ 2 = y ^ 2 + 2 * y + 1 := by ring
      linarith only [ha, hexp, hy_hi, hpR]
    linarith only [h3, h4, h5]
  have hN_ub : (5 * Real.sqrt 2 - 4) / 8 * (N : ℝ) ≤ (5 * Real.sqrt 2 - 4) / 4 * (p : ℝ) ^ 2 := by
    rw [hNR]
    have hNle : 2 * ((p : ℝ) * ((p : ℝ) - 1)) + 4 ≤ 2 * (p : ℝ) ^ 2 := by
      have : 2 * ((p : ℝ) * ((p : ℝ) - 1)) + 4 = 2 * (p : ℝ) ^ 2 - 2 * (p : ℝ) + 4 := by ring
      linarith only [this, hpR]
    have hc : 0 ≤ (5 * Real.sqrt 2 - 4) / 8 := by linarith only [hsq2_lo]
    have hmul := mul_le_mul_of_nonneg_left hNle hc
    linarith only [hmul]
  have hεN : 100 * (p : ℝ) ≤ ε * (N : ℝ) := by
    have hN_ge_p2 : (p : ℝ) ^ 2 ≤ (N : ℝ) := by
      rw [hNR]
      have h1 : (p : ℝ) ^ 2 - 2 * (p : ℝ) ≥ 0 := by
        have : (p : ℝ) ^ 2 - 2 * (p : ℝ) = (p : ℝ) * ((p : ℝ) - 2) := by ring
        have : 0 ≤ (p : ℝ) * ((p : ℝ) - 2) := mul_nonneg (by linarith only [hpR]) (by linarith only [hpR])
        linarith only [this, ‹(p : ℝ) ^ 2 - 2 * (p : ℝ) = (p : ℝ) * ((p : ℝ) - 2)›]
      have h2 : 2 * ((p : ℝ) * ((p : ℝ) - 1)) + 4 = (p : ℝ) ^ 2 + ((p : ℝ) ^ 2 - 2 * (p : ℝ)) + 4 := by ring
      linarith only [h1, h2]
    have h1 : 100 * (p : ℝ) ≤ ε * (p : ℝ) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right hεp (by linarith only [hpR] : (0 : ℝ) ≤ (p : ℝ))
      have : ε * (p : ℝ) * (p : ℝ) = ε * (p : ℝ) ^ 2 := by ring
      linarith only [hmul, this]
    have h2 : ε * (p : ℝ) ^ 2 ≤ ε * (N : ℝ) := mul_le_mul_of_nonneg_left hN_ge_p2 (le_of_lt hε)
    linarith only [h1, h2]
  have hquad_lb :
      ((5 * Real.sqrt 2 - 4) / 8 - ε) * (N : ℝ) ≤
      ((k : ℝ) ^ 2 + 3 * (k₀ : ℝ) * (k : ℝ) - 2 * (k₀ : ℝ) ^ 2) / 2
        - 4 * (k₀ : ℝ) - 2 * (k₀ : ℝ) * ((k₀ : ℝ) + 1) / ((k : ℝ) + 1) := by
    linarith only [hy_val, hdiff_k0, hN_ub, hεN, herr_div, hk0_ub, hpR]
  exact hquad_lb.trans hbound

set_option maxHeartbeats 400000 in
/-- **Full `liminf` Theorem (Erdős Problem #819, modulo Prime Number Theorem prime gaps):**
Assuming `PrimeGapHypothesis`, for every `ε > 0`, for all sufficiently large `N`, there exists
`A ⊆ {1, ..., N}` with `A.card = Nat.sqrt N` such that
`|((A + A) ∩ {1, ..., N})| ≥ ((5√2 - 4)/8 - ε) * N`. -/
theorem erdos_819_liminf_of_prime_gaps (hPNT : PrimeGapHypothesis) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ A.card = Nat.sqrt N ∧
        ((5 * Real.sqrt 2 - 4) / 8 - ε) * (N : ℝ) ≤
          (((A + A) ∩ Finset.Icc 1 N).card : ℝ) := by
  intro ε hε
  let δ : ℝ := min (1 / 10) (ε / 10)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ_le1 : δ ≤ 1 / 10 := min_le_left _ _
  have hδ_le2 : δ ≤ ε / 10 := min_le_right _ _
  obtain ⟨X₀, hX₀⟩ := hPNT δ hδ_pos
  let B₀ : ℕ := max (max X₀ 200) (Nat.ceil (200 / ε) + 200)
  refine ⟨2 * (B₀ + 2) ^ 2 + 10, ?_⟩
  intro N hN
  let X : ℕ := Nat.sqrt (N / 2 - 2)
  have hX_ge_B0 : B₀ ≤ X := by
    rw [Nat.le_sqrt]
    have h1 : (B₀ + 2) ^ 2 ≤ N / 2 - 2 := by omega
    have h2 : B₀ * B₀ ≤ (B₀ + 2) ^ 2 := by nlinarith
    exact le_trans h2 h1
  have hX_ge_X0 : X₀ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX_ge_B0
  have hX_ge_200 : 200 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX_ge_B0
  have hX_eps : 200 / ε ≤ (X : ℝ) := by
    have h1 : Nat.ceil (200 / ε) ≤ X := by
      have : Nat.ceil (200 / ε) + 200 ≤ X := le_trans (le_max_right _ _) hX_ge_B0
      omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  obtain ⟨p, hp_prime, hp_lo, hp_hi⟩ := hX₀ X hX_ge_X0
  have hp_le_X : p ≤ X := by exact_mod_cast hp_hi
  have hp100 : 100 ≤ p := by
    have hXR : (200 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX_ge_200
    have : (100 : ℝ) ≤ (p : ℝ) := by nlinarith [hp_lo, hδ_le1]
    exact_mod_cast this
  have hp3 : 3 ≤ p := by omega
  set k : ℕ := p - 1
  have hp_eq : p = k + 1 := by omega
  have hMN : 2 * (p * (p - 1)) + 4 ≤ N := by
    have h1 : p * (p - 1) ≤ X * X := Nat.mul_le_mul hp_le_X (le_trans (Nat.sub_le p 1) hp_le_X)
    have h2 : X * X ≤ N / 2 - 2 := Nat.sqrt_le (N / 2 - 2)
    omega
  have hk_le : p - 1 ≤ Nat.sqrt N := by
    rw [Nat.le_sqrt]
    have h1 : k * k ≤ p * k := Nat.mul_le_mul_right k (by omega)
    change k * k ≤ N
    have h2 : 2 * (p * k) + 4 ≤ N := hMN
    omega
  have hk0_le : 2 * ((Nat.sqrt N - (p - 1)) / 2) ≤ p * (p - 1) := by
    have hsq : Nat.sqrt N < 2 * p := by
      rw [Nat.sqrt_lt']
      have hX1 : N / 2 - 2 < (X + 1) * (X + 1) := Nat.lt_succ_sqrt (N / 2 - 2)
      have hXR : (200 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX_ge_200
      have hpR : (9 / 10 : ℝ) * (X : ℝ) ≤ (p : ℝ) := by nlinarith [hp_lo, hδ_le1]
      have hNR : (N : ℝ) ≤ 2 * ((X : ℝ) + 1) ^ 2 + 6 := by
        have hnat : N ≤ 2 * ((X + 1) * (X + 1)) + 6 := by omega
        have hcast : (N : ℝ) ≤ (2 * ((X + 1) * (X + 1)) + 6 : ℕ) := by exact_mod_cast hnat
        push_cast at hcast; linarith [sq ((X : ℝ) + 1)]
      have hltR : (N : ℝ) < (((2 * p) ^ 2 : ℕ) : ℝ) := by
        push_cast; nlinarith [hNR, hpR, hXR]
      exact_mod_cast hltR
    have hpk : 2 * p ≤ p * k := by nlinarith [hp_eq]
    change 2 * ((Nat.sqrt N - k) / 2) ≤ p * k
    omega
  obtain ⟨A, hA_sub, hA_card, hbound⟩ := erdos_819_prime_bound p N hp_prime hp3 hMN hk_le hk0_le
  refine ⟨A, hA_sub, hA_card, ?_⟩
  set k₀ : ℕ := (Nat.sqrt N - k) / 2
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq2_lo : (1.41 : ℝ) ≤ Real.sqrt 2 := by
    have := Real.sqrt_le_sqrt (show (1.41 : ℝ) ^ 2 ≤ 2 by norm_num)
    rwa [Real.sqrt_sq (by norm_num)] at this
  have hsq2_hi : Real.sqrt 2 ≤ (1.42 : ℝ) := by
    have := Real.sqrt_le_sqrt (show (2 : ℝ) ≤ (1.42 : ℝ) ^ 2 by norm_num)
    rwa [Real.sqrt_sq (by norm_num)] at this
  have hXR : (200 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX_ge_200
  have hpR : (100 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp100
  have hkR : (k : ℝ) = (p : ℝ) - 1 := by
    have : (p : ℝ) = (k : ℝ) + 1 := by exact_mod_cast hp_eq
    linarith
  have hN_lo : 2 * (X : ℝ) ^ 2 ≤ (N : ℝ) := by
    have hX_sq : X * X ≤ N / 2 - 2 := Nat.sqrt_le (N / 2 - 2)
    have hnat : 2 * (X * X) ≤ N := by omega
    have hcast : ((2 * (X * X) : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnat
    push_cast at hcast; linarith [sq (X : ℝ)]
  have hN_hi : (N : ℝ) ≤ 2 * ((X : ℝ) + 1) ^ 2 + 6 := by
    have h1 : N / 2 - 2 < (X + 1) * (X + 1) := Nat.lt_succ_sqrt (N / 2 - 2)
    have hnat : N ≤ 2 * ((X + 1) * (X + 1)) + 6 := by omega
    have hcast : (N : ℝ) ≤ (2 * ((X + 1) * (X + 1)) + 6 : ℕ) := by exact_mod_cast hnat
    push_cast at hcast; linarith [sq ((X : ℝ) + 1)]
  have hsqN_lo : Real.sqrt 2 * (X : ℝ) ≤ Real.sqrt (N : ℝ) := by
    have h1 : (Real.sqrt 2 * (X : ℝ)) ^ 2 ≤ (N : ℝ) := by
      rw [mul_pow, hsq2]; linarith
    have := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by positivity)] at this
  have hsqN_hi : Real.sqrt (N : ℝ) ≤ Real.sqrt 2 * ((X : ℝ) + 2) := by
    have h1 : (N : ℝ) ≤ (Real.sqrt 2 * ((X : ℝ) + 2)) ^ 2 := by
      rw [mul_pow, hsq2]; nlinarith [hN_hi, hXR]
    have := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by positivity)] at this
  have hNatSqrt_lo : Real.sqrt (N : ℝ) - 1 ≤ (Nat.sqrt N : ℝ) := by
    have hlt : N < (Nat.sqrt N + 1) * (Nat.sqrt N + 1) := Nat.lt_succ_sqrt N
    have h1 : (N : ℝ) < ((Nat.sqrt N : ℝ) + 1) ^ 2 := by
      have hcast : (N : ℝ) < ((Nat.sqrt N + 1) * (Nat.sqrt N + 1) : ℕ) := by exact_mod_cast hlt
      push_cast at hcast; linarith [sq ((Nat.sqrt N : ℝ) + 1)]
    have := Real.sqrt_le_sqrt (le_of_lt h1)
    rw [Real.sqrt_sq (by positivity)] at this
    linarith
  have hNatSqrt_hi : (Nat.sqrt N : ℝ) ≤ Real.sqrt (N : ℝ) := by
    have hle : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
    have h1 : ((Nat.sqrt N : ℝ)) ^ 2 ≤ (N : ℝ) := by
      have hcast : ((Nat.sqrt N * Nat.sqrt N : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hle
      push_cast at hcast; linarith [sq (Nat.sqrt N : ℝ)]
    have := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by positivity)] at this
  have hk_lo_X : (1 - δ) * (X : ℝ) - 1 ≤ (k : ℝ) := by linarith [hp_lo, hkR]
  have hk_hi_X : (k : ℝ) ≤ (X : ℝ) := by linarith [hp_hi, hkR]
  have hk_lo_9 : 0.85 * (X : ℝ) ≤ (k : ℝ) := by nlinarith [hk_lo_X, hδ_le1, hXR]
  have hk0_lo : (Real.sqrt 2 * (X : ℝ) - (k : ℝ) - 2) / 2 ≤ (k₀ : ℝ) := by
    have hdiv : Nat.sqrt N - k ≤ 2 * k₀ + 1 := by omega
    have hcast : ((Nat.sqrt N - k : ℕ) : ℝ) ≤ (2 * k₀ + 1 : ℕ) := by exact_mod_cast hdiv
    rw [Nat.cast_sub hk_le] at hcast
    push_cast at hcast
    linarith [hNatSqrt_lo, hsqN_lo]
  have hk0_hi : (k₀ : ℝ) ≤ (Real.sqrt 2 * ((X : ℝ) + 2) - (k : ℝ)) / 2 := by
    have hdiv : 2 * k₀ ≤ Nat.sqrt N - k := by omega
    have hcast : ((2 * k₀ : ℕ) : ℝ) ≤ ((Nat.sqrt N - k : ℕ) : ℝ) := by exact_mod_cast hdiv
    rw [Nat.cast_sub hk_le] at hcast
    push_cast at hcast
    linarith [hNatSqrt_hi, hsqN_hi]
  have hk0_nonneg : (0 : ℝ) ≤ (k₀ : ℝ) := Nat.cast_nonneg k₀
  have hsq2X_lo : 1.41 * (X : ℝ) ≤ Real.sqrt 2 * (X : ℝ) :=
    mul_le_mul_of_nonneg_right hsq2_lo (by linarith [hXR])
  have hsq2X_hi : Real.sqrt 2 * (X : ℝ) ≤ 1.42 * (X : ℝ) :=
    mul_le_mul_of_nonneg_right hsq2_hi (by linarith [hXR])
  have hk0_ub : (k₀ : ℝ) ≤ 0.35 * (X : ℝ) := by
    have : Real.sqrt 2 * ((X : ℝ) + 2) ≤ 1.42 * (X : ℝ) + 3 := by linarith [hsq2X_hi, hsq2_hi]
    linarith [hk0_hi, hk_lo_9, this, hXR]
  have herr_div : 2 * (k₀ : ℝ) * ((k₀ : ℝ) + 1) / ((k : ℝ) + 1) ≤ 2 * (X : ℝ) := by
    have hk1_eq : (k : ℝ) + 1 = (p : ℝ) := by linarith [hkR]
    rw [hk1_eq, div_le_iff₀ (by linarith [hpR])]
    have hp_lo_9 : 0.9 * (X : ℝ) ≤ (p : ℝ) := by
      have : (0.9 : ℝ) ≤ 1 - δ := by linarith [hδ_le1]
      exact (mul_le_mul_of_nonneg_right this (by linarith [hXR])).trans hp_lo
    have h1 : 2 * (k₀ : ℝ) ≤ 0.7 * (X : ℝ) := by linarith [hk0_ub]
    have h2 : (k₀ : ℝ) + 1 ≤ 0.4 * (X : ℝ) := by linarith [hk0_ub, hXR]
    have h3 : 2 * (k₀ : ℝ) * ((k₀ : ℝ) + 1) ≤ (0.7 * (X : ℝ)) * (0.4 * (X : ℝ)) :=
      mul_le_mul h1 h2 (by positivity) (by linarith [hXR])
    have h4 : (2 * (X : ℝ)) * (0.9 * (X : ℝ)) ≤ 2 * (X : ℝ) * (p : ℝ) :=
      mul_le_mul_of_nonneg_left hp_lo_9 (by linarith [hXR])
    have h5 : (0.7 * (X : ℝ)) * (0.4 * (X : ℝ)) ≤ (2 * (X : ℝ)) * (0.9 * (X : ℝ)) := by
      have : (0 : ℝ) ≤ (X : ℝ) ^ 2 := sq_nonneg (X : ℝ)
      linarith [sq (X : ℝ)]
    linarith
  have hεX : 200 ≤ ε * (X : ℝ) := by
    have := (div_le_iff₀ hε).mp hX_eps
    linarith
  set s : ℝ := Real.sqrt 2 * (X : ℝ)
  set y : ℝ := (s - (k : ℝ)) / 2
  have hy_id : ((k : ℝ) ^ 2 + 3 * y * (k : ℝ) - 2 * y ^ 2) / 2 =
      (-2 * (k : ℝ) ^ 2 + 5 * s * (k : ℝ) - s ^ 2) / 4 := by
    simp only [y]; ring
  have hstep1 :
      ((-2 * (k : ℝ) ^ 2 + 5 * s * (k : ℝ) - s ^ 2) / 4) - 10 * (X : ℝ) ≤
      ((k : ℝ) ^ 2 + 3 * (k₀ : ℝ) * (k : ℝ) - 2 * (k₀ : ℝ) ^ 2) / 2 := by
    rw [← hy_id]
    have h1 : y - 1 ≤ (k₀ : ℝ) := by simp only [y, s]; linarith [hk0_lo]
    have h2 : (k₀ : ℝ) ≤ y + 2 := by
      have : Real.sqrt 2 * ((X : ℝ) + 2) = s + 2 * Real.sqrt 2 := by simp only [s]; ring
      simp only [y]; linarith [hk0_hi, this, hsq2_hi]
    have hy_lo : 0.2 * (X : ℝ) ≤ y := by simp only [y, s]; linarith [hk_hi_X, hsq2X_lo]
    have hy_hi : y ≤ 0.3 * (X : ℝ) := by simp only [y, s]; linarith [hk_lo_9, hsq2X_hi]
    have h3 : 3 * (y - 1) * (k : ℝ) ≤ 3 * (k₀ : ℝ) * (k : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith only [h1]) (by linarith only [hk_lo_9, hXR])
    have h4 : (k₀ : ℝ) ^ 2 ≤ (y + 2) ^ 2 := by
      have : (k₀ : ℝ) * (k₀ : ℝ) ≤ (y + 2) * (y + 2) :=
        mul_le_mul h2 h2 hk0_nonneg (by linarith only [hy_lo, hXR])
      linarith only [this, sq (k₀ : ℝ), sq (y + 2)]
    have hexp : (y + 2) ^ 2 = y ^ 2 + 4 * y + 4 := by ring
    have hexp2 : 3 * (y - 1) * (k : ℝ) = 3 * y * (k : ℝ) - 3 * (k : ℝ) := by ring
    linarith only [h3, h4, hexp, hexp2, hk_hi_X, hy_hi, hXR]
  have hstep2 :
      (5 * Real.sqrt 2 - 4) / 4 * (X : ℝ) ^ 2 - 2 * (δ * (X : ℝ) + 1) * (X : ℝ) ≤
      (-2 * (k : ℝ) ^ 2 + 5 * s * (k : ℝ) - s ^ 2) / 4 := by
    have hfactor :
        (5 * Real.sqrt 2 - 4) / 4 * (X : ℝ) ^ 2 -
        (-2 * (k : ℝ) ^ 2 + 5 * s * (k : ℝ) - s ^ 2) / 4 =
        ((X : ℝ) - (k : ℝ)) * (5 * Real.sqrt 2 * (X : ℝ) - 2 * (X : ℝ) - 2 * (k : ℝ)) / 4 := by
      simp only [s]; rw [mul_pow, hsq2]; ring
    have hdiff_k : 0 ≤ (X : ℝ) - (k : ℝ) := by linarith only [hk_hi_X]
    have hdiff_k_hi : (X : ℝ) - (k : ℝ) ≤ δ * (X : ℝ) + 1 := by linarith only [hk_lo_X]
    have hcoeff : 5 * Real.sqrt 2 * (X : ℝ) - 2 * (X : ℝ) - 2 * (k : ℝ) ≤ 4 * (X : ℝ) := by
      have : 5 * Real.sqrt 2 * (X : ℝ) = 5 * (Real.sqrt 2 * (X : ℝ)) := by ring
      linarith only [hk_lo_9, hsq2X_hi, this]
    have hcoeff_nn : 0 ≤ 5 * Real.sqrt 2 * (X : ℝ) - 2 * (X : ℝ) - 2 * (k : ℝ) := by
      have : 5 * Real.sqrt 2 * (X : ℝ) = 5 * (Real.sqrt 2 * (X : ℝ)) := by ring
      linarith only [hk_hi_X, hsq2X_lo, this]
    have hmul : ((X : ℝ) - (k : ℝ)) * (5 * Real.sqrt 2 * (X : ℝ) - 2 * (X : ℝ) - 2 * (k : ℝ)) ≤
        (δ * (X : ℝ) + 1) * (4 * (X : ℝ)) :=
      mul_le_mul hdiff_k_hi hcoeff hcoeff_nn (by linarith only [hdiff_k, hdiff_k_hi])
    have h4x : (δ * (X : ℝ) + 1) * (4 * (X : ℝ)) / 4 = (δ * (X : ℝ) + 1) * (X : ℝ) := by ring
    have hdx_nn : 0 ≤ (δ * (X : ℝ) + 1) * (X : ℝ) :=
      mul_nonneg (by linarith only [hdiff_k, hdiff_k_hi]) (by linarith only [hXR])
    linarith only [hfactor, hmul, h4x, hdx_nn]
  have hN_ub : (5 * Real.sqrt 2 - 4) / 8 * (N : ℝ) ≤
      (5 * Real.sqrt 2 - 4) / 4 * (X : ℝ) ^ 2 + 4 * (X : ℝ) := by
    have h1 : (N : ℝ) ≤ 2 * (X : ℝ) ^ 2 + 5 * (X : ℝ) := by
      have : 2 * ((X : ℝ) + 1) ^ 2 + 6 = 2 * (X : ℝ) ^ 2 + 4 * (X : ℝ) + 8 := by ring
      linarith only [hN_hi, this, hXR]
    have hc_lo : 0 ≤ (5 * Real.sqrt 2 - 4) / 8 := by linarith only [hsq2_lo]
    have hc_hi : (5 * Real.sqrt 2 - 4) / 8 ≤ 0.5 := by linarith only [hsq2_hi]
    have h2 : (5 * Real.sqrt 2 - 4) / 8 * (N : ℝ) ≤ (5 * Real.sqrt 2 - 4) / 8 * (2 * (X : ℝ) ^ 2 + 5 * (X : ℝ)) :=
      mul_le_mul_of_nonneg_left h1 hc_lo
    have h3 : (5 * Real.sqrt 2 - 4) / 8 * (5 * (X : ℝ)) ≤ 0.5 * (5 * (X : ℝ)) :=
      mul_le_mul_of_nonneg_right hc_hi (by linarith only [hXR])
    have hexp : (5 * Real.sqrt 2 - 4) / 8 * (2 * (X : ℝ) ^ 2 + 5 * (X : ℝ)) =
        (5 * Real.sqrt 2 - 4) / 4 * (X : ℝ) ^ 2 + (5 * Real.sqrt 2 - 4) / 8 * (5 * (X : ℝ)) := by ring
    linarith only [h2, h3, hexp, hXR]
  have hδX2 : 2 * (δ * (X : ℝ) + 1) * (X : ℝ) ≤ ε / 5 * (X : ℝ) ^ 2 + 2 * (X : ℝ) := by
    have h1 : δ * (X : ℝ) ≤ ε / 10 * (X : ℝ) := mul_le_mul_of_nonneg_right hδ_le2 (by linarith only [hXR])
    have h2 : 2 * (δ * (X : ℝ)) * (X : ℝ) ≤ 2 * (ε / 10 * (X : ℝ)) * (X : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith only [h1]) (by linarith only [hXR])
    have hexp1 : 2 * (δ * (X : ℝ) + 1) * (X : ℝ) = 2 * (δ * (X : ℝ)) * (X : ℝ) + 2 * (X : ℝ) := by ring
    have hexp2 : 2 * (ε / 10 * (X : ℝ)) * (X : ℝ) = ε / 5 * (X : ℝ) ^ 2 := by ring
    linarith only [h2, hexp1, hexp2]
  have hεN : 200 * (X : ℝ) + ε / 5 * (X : ℝ) ^ 2 ≤ ε * (N : ℝ) := by
    have h1 : 200 * (X : ℝ) ≤ ε * (X : ℝ) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right hεX (by linarith only [hXR] : (0 : ℝ) ≤ (X : ℝ))
      have : ε * (X : ℝ) * (X : ℝ) = ε * (X : ℝ) ^ 2 := by ring
      linarith only [hmul, this]
    have h2 : 2 * ε * (X : ℝ) ^ 2 ≤ ε * (N : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hN_lo (le_of_lt hε)
      linarith only [hmul]
    have h3 : 0 ≤ ε * (X : ℝ) ^ 2 := by positivity
    linarith only [h1, h2, h3]
  have hquad_lb :
      ((5 * Real.sqrt 2 - 4) / 8 - ε) * (N : ℝ) ≤
      ((k : ℝ) ^ 2 + 3 * (k₀ : ℝ) * (k : ℝ) - 2 * (k₀ : ℝ) ^ 2) / 2
        - 4 * (k₀ : ℝ) - 2 * (k₀ : ℝ) * ((k₀ : ℝ) + 1) / ((k : ℝ) + 1) := by
    linarith only [hstep1, hstep2, hN_ub, hδX2, hεN, herr_div, hk0_ub, hXR]
  exact hquad_lb.trans hbound

end Erdos819
