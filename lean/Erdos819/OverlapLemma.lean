module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.ZMod.Basic
public import Erdos819.RuzsaSidon

open scoped Pointwise
open Finset

@[expose] public section

namespace Erdos819

/-- The integer lift of the cyclic shift `S₀ + r` inside `{0, ..., M - 1}`. -/
def shiftedSet {M : ℕ} (S₀ : Finset (ZMod M)) (r : ZMod M) : Finset ℕ :=
  S₀.image (fun s => (s + r).val)

lemma shiftedSet_card {M : ℕ} [NeZero M] (S₀ : Finset (ZMod M)) (r : ZMod M) :
    (shiftedSet S₀ r).card = S₀.card := by
  apply Finset.card_image_of_injective
  intro a b hab
  have h1 : a + r = b + r := ZMod.val_injective M hab
  exact add_right_cancel h1

lemma shiftedSet_lt {M : ℕ} [NeZero M] (S₀ : Finset (ZMod M)) (r : ZMod M) :
    ∀ x ∈ shiftedSet S₀ r, x < M := by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨s, _, rfl⟩
  exact ZMod.val_lt (s + r)

/-- A Sidon set in `ZMod M` lifts under any cyclic shift to a Sidon set in `ℕ`. -/
lemma shiftedSet_sidon_nat {M : ℕ} [NeZero M] {S₀ : Finset (ZMod M)}
    (hS₀ : IsSidonMod S₀) (r : ZMod M) :
    ∀ a ∈ shiftedSet S₀ r, ∀ b ∈ shiftedSet S₀ r,
    ∀ c ∈ shiftedSet S₀ r, ∀ d ∈ shiftedSet S₀ r,
      a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  intro a ha b hb c hc d hd hab
  rcases Finset.mem_image.mp ha with ⟨s₁, hs₁, rfl⟩
  rcases Finset.mem_image.mp hb with ⟨s₂, hs₂, rfl⟩
  rcases Finset.mem_image.mp hc with ⟨s₃, hs₃, rfl⟩
  rcases Finset.mem_image.mp hd with ⟨s₄, hs₄, rfl⟩
  have hmod : (s₁ + r) + (s₂ + r) = (s₃ + r) + (s₄ + r) := by
    have hcast : (((s₁ + r).val + (s₂ + r).val : ℕ) : ZMod M) =
                 (((s₃ + r).val + (s₄ + r).val : ℕ) : ZMod M) := by rw [hab]
    simpa [Nat.cast_add, ZMod.natCast_zmod_val] using hcast
  have hsum : s₁ + s₂ = s₃ + s₄ := by
    have h1 : (s₁ + s₂) + (r + r) = (s₃ + s₄) + (r + r) := by
      calc (s₁ + s₂) + (r + r) = (s₁ + r) + (s₂ + r) := by ring
      _ = (s₃ + r) + (s₄ + r) := hmod
      _ = (s₃ + s₄) + (r + r) := by ring
    exact add_right_cancel h1
  rcases hS₀ s₁ hs₁ s₂ hs₂ s₃ hs₃ s₄ hs₄ hsum with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left; exact ⟨rfl, rfl⟩
  · right; exact ⟨rfl, rfl⟩

/-- The sumset of a `k`-element Sidon set in `ℕ` satisfies `2 * |S + S| ≥ k * (k + 1)`. -/
lemma two_mul_card_sumset_sidon {S : Finset ℕ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)) :
    S.card * (S.card + 1) ≤ 2 * (S + S).card := by
  -- Map `S ×ˢ S` into `S + S` via `p ↦ p.1 + p.2`.
  -- Off-diagonal fibers have size ≤ 2, diagonal elements are distinct and have fiber size 1.
  have hdiag : (S.image (fun a => a + a)).card = S.card := by
    apply Finset.card_image_of_injective
    intro a b hab; dsimp only at hab; omega
  have hdiag_sub : S.image (fun a => a + a) ⊆ S + S := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    exact Finset.add_mem_add ha ha
  -- Partition `S ×ˢ S` by fibers over `S + S`
  have hcard_prod : (S ×ˢ S).card =
      ∑ u ∈ S + S, ((S ×ˢ S).filter (fun p => p.1 + p.2 = u)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext ⟨a, b⟩
      simp only [Finset.mem_product, Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · intro ⟨ha, hb⟩
        exact ⟨a + b, Finset.add_mem_add ha hb, ⟨ha, hb⟩, rfl⟩
      · rintro ⟨_, _, ⟨ha, hb⟩, _⟩
        exact ⟨ha, hb⟩
    · intro u _ v _ huv
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter] at hp1 hp2
      exact huv (hp1.2.symm.trans hp2.2)
  have hfiber : ∀ u ∈ S + S,
      ((S ×ˢ S).filter (fun p => p.1 + p.2 = u)).card ≤
        if u ∈ S.image (fun a => a + a) then 1 else 2 := by
    intro u hu
    split_ifs with hdu
    · rcases Finset.mem_image.mp hdu with ⟨a, ha, rfl⟩
      calc ((S ×ˢ S).filter (fun p => p.1 + p.2 = a + a)).card
          ≤ ({(a, a)} : Finset (ℕ × ℕ)).card := by
            apply Finset.card_le_card
            intro ⟨c, d⟩ hcd
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, Prod.mk.injEq] at hcd ⊢
            rcases hS c hcd.1.1 d hcd.1.2 a ha a ha hcd.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
        _ = 1 := Finset.card_singleton _
    · rcases Finset.mem_add.mp hu with ⟨a, ha, b, hb, rfl⟩
      calc ((S ×ˢ S).filter (fun p => p.1 + p.2 = a + b)).card
          ≤ ({(a, b), (b, a)} : Finset (ℕ × ℕ)).card := by
            apply Finset.card_le_card
            intro ⟨c, d⟩ hcd
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
              Finset.mem_singleton, Prod.mk.injEq] at hcd ⊢
            exact hS c hcd.1.1 d hcd.1.2 a ha b hb hcd.2
        _ ≤ 2 := Finset.card_le_two
  have hsum_le : (S ×ˢ S).card ≤
      ∑ u ∈ S + S, (if u ∈ S.image (fun a => a + a) then 1 else 2) := by
    rw [hcard_prod]
    exact Finset.sum_le_sum hfiber
  have hrhs : ∑ u ∈ S + S, (if u ∈ S.image (fun a => a + a) then 1 else 2) +
      (S.image (fun a => a + a)).card = 2 * (S + S).card := by
    have h1 : ∀ u ∈ S + S, (if u ∈ S.image (fun a => a + a) then 1 else 2) +
        (if u ∈ S.image (fun a => a + a) then 1 else 0) = 2 := by
      intro u _; split_ifs <;> rfl
    calc ∑ u ∈ S + S, (if u ∈ S.image (fun a => a + a) then 1 else 2) +
          (S.image (fun a => a + a)).card
        = ∑ u ∈ S + S, (if u ∈ S.image (fun a => a + a) then 1 else 2) +
          ∑ u ∈ S + S, (if u ∈ S.image (fun a => a + a) then 1 else 0) := by
            rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hdiag_sub]
            simp
      _ = ∑ u ∈ S + S, ((if u ∈ S.image (fun a => a + a) then 1 else 2) +
            (if u ∈ S.image (fun a => a + a) then 1 else 0)) := (Finset.sum_add_distrib).symm
      _ = ∑ _u ∈ S + S, 2 := Finset.sum_congr rfl h1
      _ = 2 * (S + S).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [Finset.card_product] at hsum_le
  rw [hdiag] at hrhs
  nlinarith

/-- For any Sidon set `S ⊆ ℕ` and any `t₁ < t₂`, `|(S + t₁) ∩ (S + t₂)| ≤ 1`. -/
lemma card_translate_inter_le_one {S : Finset ℕ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c))
    {t₁ t₂ : ℕ} (ht : t₁ < t₂) :
    ((S.image (· + t₁)) ∩ (S.image (· + t₂))).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx y hy
  simp only [Finset.mem_inter, Finset.mem_image] at hx hy
  rcases hx with ⟨⟨a₁, ha₁, rfl⟩, ⟨b₁, hb₁, h1⟩⟩
  rcases hy with ⟨⟨a₂, ha₂, rfl⟩, ⟨b₂, hb₂, h2⟩⟩
  have heq : a₁ + b₂ = a₂ + b₁ := by omega
  rcases hS a₁ ha₁ b₂ hb₂ a₂ ha₂ b₁ hb₁ heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · rfl
  · omega

/-- Second-order Bonferroni inequality for a finite indexed family of `Finset ℕ`. -/
lemma bonferroni_biUnion (F : ℕ → Finset ℕ) (m : ℕ) :
    ∑ t ∈ Finset.Icc 1 m, (F t).card ≤
      ((Finset.Icc 1 m).biUnion F).card +
        ∑ t ∈ Finset.Icc 1 m, ∑ t' ∈ Finset.Icc (t + 1) m, (F t ∩ F t').card := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hIcc, Finset.sum_insert hnotmem, Finset.biUnion_insert]
    set B := (Finset.Icc 1 m).biUnion F
    have hunion : (F (m + 1) ∪ B).card + (F (m + 1) ∩ B).card = (F (m + 1)).card + B.card :=
      Finset.card_union_add_card_inter (F (m + 1)) B
    have hinter : (F (m + 1) ∩ B).card ≤ ∑ t ∈ Finset.Icc 1 m, (F t ∩ F (m + 1)).card := by
      have hsub : F (m + 1) ∩ B ⊆ (Finset.Icc 1 m).biUnion (fun t => F t ∩ F (m + 1)) := by
        intro x hx
        simp only [Finset.mem_inter, Finset.mem_biUnion, B] at hx ⊢
        rcases hx with ⟨hxm, ⟨t, ht, hxt⟩⟩
        exact ⟨t, ht, hxt, hxm⟩
      exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hdouble :
        ∑ t ∈ insert (m + 1) (Finset.Icc 1 m), ∑ t' ∈ Finset.Icc (t + 1) (m + 1), (F t ∩ F t').card =
        (∑ t ∈ Finset.Icc 1 m, ∑ t' ∈ Finset.Icc (t + 1) m, (F t ∩ F t').card) +
        ∑ t ∈ Finset.Icc 1 m, (F t ∩ F (m + 1)).card := by
      rw [Finset.sum_insert hnotmem]
      have hempty : Finset.Icc (m + 1 + 1) (m + 1) = ∅ := by
        ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      rw [hempty, Finset.sum_empty, zero_add]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro t ht
      have htm : t ≤ m := (Finset.mem_Icc.mp ht).2
      have hsplit : Finset.Icc (t + 1) (m + 1) = insert (m + 1) (Finset.Icc (t + 1) m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnm : m + 1 ∉ Finset.Icc (t + 1) m := by simp
      rw [hsplit, Finset.sum_insert hnm, add_comm]
    rw [hdouble]
    omega

/-- Double sum of `1` over `1 ≤ t < t' ≤ m` equals `m * (m - 1) / 2` (in `2 *` form). -/
lemma two_mul_sum_Icc_lt (m : ℕ) :
    2 * (∑ t ∈ Finset.Icc 1 m, ∑ _t' ∈ Finset.Icc (t + 1) m, (1 : ℕ)) = m * (m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hIcc, Finset.sum_insert hnotmem]
    have hempty : Finset.Icc (m + 1 + 1) (m + 1) = ∅ := by
      ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hempty, Finset.sum_empty, zero_add]
    have hstep :
        ∑ t ∈ Finset.Icc 1 m, ∑ _t' ∈ Finset.Icc (t + 1) (m + 1), (1 : ℕ) =
        (∑ t ∈ Finset.Icc 1 m, ∑ _t' ∈ Finset.Icc (t + 1) m, (1 : ℕ)) + m := by
      have h1 : ∀ t ∈ Finset.Icc 1 m,
          ∑ _t' ∈ Finset.Icc (t + 1) (m + 1), (1 : ℕ) =
          (∑ _t' ∈ Finset.Icc (t + 1) m, (1 : ℕ)) + 1 := by
        intro t ht
        have htm : t ≤ m := (Finset.mem_Icc.mp ht).2
        have hsplit : Finset.Icc (t + 1) (m + 1) = insert (m + 1) (Finset.Icc (t + 1) m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnm : m + 1 ∉ Finset.Icc (t + 1) m := by simp
        rw [hsplit, Finset.sum_insert hnm, add_comm]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc]
      simp
    rw [hstep, mul_add, ih]
    cases m with
    | zero => simp
    | succ m' =>
      simp only [Nat.add_sub_cancel]
      ring

/-- **Cyclic-Shift Overlap Lemma (Ordered-Triple Form):**
For any Sidon set `S₀ ⊆ ZMod M` of cardinality `k` and any `t` with `1 ≤ t` and `2 * t ≤ M`,
the sum of overlaps across all cyclic shifts `r ∈ ZMod M` satisfies
`2 * ∑ r, (|(S_r + t) ∩ (S_r + S_r)| + |(S_r + M - t) ∩ (S_r + S_r)|) ≤ k³ + 4k² + 8kt`. -/
theorem sum_cyclic_overlap_le {M : ℕ} [NeZero M] {S₀ : Finset (ZMod M)}
    (hS₀ : IsSidonMod S₀) {t : ℕ} (ht1 : 1 ≤ t) (ht2 : 2 * t ≤ M) :
    2 * ∑ r : ZMod M,
      (((shiftedSet S₀ r).image (· + t) ∩ (shiftedSet S₀ r + shiftedSet S₀ r)).card +
       ((shiftedSet S₀ r).image (· + (M - t)) ∩ (shiftedSet S₀ r + shiftedSet S₀ r)).card)
      ≤ S₀.card ^ 3 + 4 * S₀.card ^ 2 + 8 * S₀.card * t := by
  set k := S₀.card
  -- For each r, bound `2 * hit1(r)` by ordered triples + diagonal triples
  let pred1 (r : ZMod M) (p : ZMod M × ZMod M × ZMod M) : Prop :=
    (p.1 + r).val + t = (p.2.1 + r).val + (p.2.2 + r).val
  let pred2 (r : ZMod M) (p : ZMod M × ZMod M × ZMod M) : Prop :=
    (p.1 + r).val + (M - t) = (p.2.1 + r).val + (p.2.2 + r).val
  let T := S₀ ×ˢ (S₀ ×ˢ S₀)
  have hhit_bound : ∀ (r : ZMod M) (c : ℕ),
      2 * ((shiftedSet S₀ r).image (· + c) ∩ (shiftedSet S₀ r + shiftedSet S₀ r)).card ≤
      (T.filter (fun p => (p.1 + r).val + c = (p.2.1 + r).val + (p.2.2 + r).val)).card +
      ((S₀ ×ˢ S₀).filter (fun p => (p.1 + r).val + c = (p.2 + r).val + (p.2 + r).val)).card := by
    intro r c
    set H := (shiftedSet S₀ r).image (· + c) ∩ (shiftedSet S₀ r + shiftedSet S₀ r)
    -- Map each `x ∈ H` to its witnesses in `T` (2 if s₂ ≠ s₃, 1 if s₂ = s₃ plus 1 in diagonal)
    have hstep : ∑ x ∈ H, (2 : ℕ) ≤
        ∑ x ∈ H, ((T.filter (fun p => (p.1 + r).val + c = x ∧ (p.2.1 + r).val + (p.2.2 + r).val = x)).card +
          ((S₀ ×ˢ S₀).filter (fun p => (p.1 + r).val + c = x ∧ (p.2 + r).val + (p.2 + r).val = x)).card) := by
      apply Finset.sum_le_sum
      intro x hx
      simp only [H, Finset.mem_inter, Finset.mem_image, Finset.mem_add] at hx
      rcases hx with ⟨⟨a, ha, rfl⟩, ⟨b, hb, d, hd, hbd⟩⟩
      rcases Finset.mem_image.mp ha with ⟨s₁, hs₁, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨s₂, hs₂, rfl⟩
      rcases Finset.mem_image.mp hd with ⟨s₃, hs₃, rfl⟩
      by_cases h23 : s₂ = s₃
      · subst h23
        have h1 : (s₁, s₂, s₂) ∈ T.filter (fun p => (p.1 + r).val + c = (s₁ + r).val + c ∧
            (p.2.1 + r).val + (p.2.2 + r).val = (s₁ + r).val + c) := by
          simp [T, hs₁, hs₂, hbd]
        have h2 : (s₁, s₂) ∈ (S₀ ×ˢ S₀).filter (fun p => (p.1 + r).val + c = (s₁ + r).val + c ∧
            (p.2 + r).val + (p.2 + r).val = (s₁ + r).val + c) := by
          simp [hs₁, hs₂, hbd]
        have hc1 : 1 ≤ (T.filter (fun p => (p.1 + r).val + c = (s₁ + r).val + c ∧
            (p.2.1 + r).val + (p.2.2 + r).val = (s₁ + r).val + c)).card :=
          Finset.card_pos.mpr ⟨_, h1⟩
        have hc2 : 1 ≤ ((S₀ ×ˢ S₀).filter (fun p => (p.1 + r).val + c = (s₁ + r).val + c ∧
            (p.2 + r).val + (p.2 + r).val = (s₁ + r).val + c)).card :=
          Finset.card_pos.mpr ⟨_, h2⟩
        omega
      · have h1 : (s₁, s₂, s₃) ∈ T.filter (fun p => (p.1 + r).val + c = (s₁ + r).val + c ∧
            (p.2.1 + r).val + (p.2.2 + r).val = (s₁ + r).val + c) := by
          simp [T, hs₁, hs₂, hs₃, hbd]
        have h2 : (s₁, s₃, s₂) ∈ T.filter (fun p => (p.1 + r).val + c = (s₁ + r).val + c ∧
            (p.2.1 + r).val + (p.2.2 + r).val = (s₁ + r).val + c) := by
          simp only [Finset.mem_filter, T, Finset.mem_product]
          exact ⟨⟨hs₁, hs₃, hs₂⟩, trivial, by omega⟩
        have hne : (s₁, s₂, s₃) ≠ (s₁, s₃, s₂) := by
          intro heq; exact h23 (congrArg (fun q => q.2.1) heq)
        have hc1 : 2 ≤ (T.filter (fun p => (p.1 + r).val + c = (s₁ + r).val + c ∧
            (p.2.1 + r).val + (p.2.2 + r).val = (s₁ + r).val + c)).card := by
          calc 2 = ({(s₁, s₂, s₃), (s₁, s₃, s₂)} : Finset _).card := (Finset.card_pair hne).symm
            _ ≤ _ := Finset.card_le_card (Finset.insert_subset h1 (Finset.singleton_subset_iff.mpr h2))
        omega
    have hlhs : ∑ _x ∈ H, (2 : ℕ) = 2 * H.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hlhs, Finset.sum_add_distrib] at hstep
    have hdisj1 : ∑ x ∈ H, (T.filter (fun p => (p.1 + r).val + c = x ∧
        (p.2.1 + r).val + (p.2.2 + r).val = x)).card ≤
        (T.filter (fun p => (p.1 + r).val + c = (p.2.1 + r).val + (p.2.2 + r).val)).card := by
      rw [← Finset.card_biUnion]
      · apply Finset.card_le_card
        intro p hp
        simp only [Finset.mem_biUnion, Finset.mem_filter] at hp ⊢
        rcases hp with ⟨x, _, hpT, h1, h2⟩
        exact ⟨hpT, h1.trans h2.symm⟩
      · intro x _ y _ hxy
        rw [Function.onFun, Finset.disjoint_left]
        intro p hp1 hp2
        simp only [Finset.mem_filter] at hp1 hp2
        exact hxy (hp1.2.1.symm.trans hp2.2.1)
    have hdisj2 : ∑ x ∈ H, ((S₀ ×ˢ S₀).filter (fun p => (p.1 + r).val + c = x ∧
        (p.2 + r).val + (p.2 + r).val = x)).card ≤
        ((S₀ ×ˢ S₀).filter (fun p => (p.1 + r).val + c = (p.2 + r).val + (p.2 + r).val)).card := by
      rw [← Finset.card_biUnion]
      · apply Finset.card_le_card
        intro p hp
        simp only [Finset.mem_biUnion, Finset.mem_filter] at hp ⊢
        rcases hp with ⟨x, _, hpS, h1, h2⟩
        exact ⟨hpS, h1.trans h2.symm⟩
      · intro x _ y _ hxy
        rw [Function.onFun, Finset.disjoint_left]
        intro p hp1 hp2
        simp only [Finset.mem_filter] at hp1 hp2
        exact hxy (hp1.2.1.symm.trans hp2.2.1)
    omega
  -- Sum over all r : ZMod M
  have hsum_all :
      2 * ∑ r : ZMod M,
        (((shiftedSet S₀ r).image (· + t) ∩ (shiftedSet S₀ r + shiftedSet S₀ r)).card +
         ((shiftedSet S₀ r).image (· + (M - t)) ∩ (shiftedSet S₀ r + shiftedSet S₀ r)).card) ≤
      (∑ r : ZMod M, (T.filter (pred1 r)).card) +
      (∑ r : ZMod M, (T.filter (pred2 r)).card) +
      (∑ r : ZMod M, ((S₀ ×ˢ S₀).filter (fun p => (p.1 + r).val + t = (p.2 + r).val + (p.2 + r).val)).card) +
      (∑ r : ZMod M, ((S₀ ×ˢ S₀).filter (fun p => (p.1 + r).val + (M - t) = (p.2 + r).val + (p.2 + r).val)).card) := by
    rw [Finset.mul_sum]
    calc ∑ r : ZMod M, 2 *
          (((shiftedSet S₀ r).image (· + t) ∩ (shiftedSet S₀ r + shiftedSet S₀ r)).card +
           ((shiftedSet S₀ r).image (· + (M - t)) ∩ (shiftedSet S₀ r + shiftedSet S₀ r)).card)
        ≤ ∑ r : ZMod M,
          ((T.filter (pred1 r)).card + (T.filter (pred2 r)).card +
           ((S₀ ×ˢ S₀).filter (fun p => (p.1 + r).val + t = (p.2 + r).val + (p.2 + r).val)).card +
           ((S₀ ×ˢ S₀).filter (fun p => (p.1 + r).val + (M - t) = (p.2 + r).val + (p.2 + r).val)).card) := by
          apply Finset.sum_le_sum
          intro r _
          have h1 := hhit_bound r t
          have h2 := hhit_bound r (M - t)
          dsimp only [pred1, pred2]
          omega
      _ = _ := by simp only [Finset.sum_add_distrib]
  -- Bound each diagonal sum by k^2: for each (s₁, s₂), at most 1 value of r satisfies the mod M equation!
  have hdiag_bound : ∀ c : ℕ,
      ∑ r : ZMod M, ((S₀ ×ˢ S₀).filter (fun p => (p.1 + r).val + c = (p.2 + r).val + (p.2 + r).val)).card
      ≤ k ^ 2 := by
    intro c
    have hswap : ∑ r : ZMod M, ((S₀ ×ˢ S₀).filter (fun p => (p.1 + r).val + c = (p.2 + r).val + (p.2 + r).val)).card =
        ∑ p ∈ S₀ ×ˢ S₀, (Finset.univ.filter (fun r : ZMod M => (p.1 + r).val + c = (p.2 + r).val + (p.2 + r).val)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap]
    calc ∑ p ∈ S₀ ×ˢ S₀, (Finset.univ.filter (fun r : ZMod M => (p.1 + r).val + c = (p.2 + r).val + (p.2 + r).val)).card
        ≤ ∑ _p ∈ S₀ ×ˢ S₀, 1 := by
          apply Finset.sum_le_sum
          intro p _
          rw [Finset.card_le_one]
          intro r₁ hr₁ r₂ hr₂
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
          have hm1 : (p.1 + r₁) + (c : ZMod M) = (p.2 + r₁) + (p.2 + r₁) := by
            have := congrArg (Nat.cast (R := ZMod M)) hr₁
            simpa [Nat.cast_add, ZMod.natCast_zmod_val] using this
          have hm2 : (p.1 + r₂) + (c : ZMod M) = (p.2 + r₂) + (p.2 + r₂) := by
            have := congrArg (Nat.cast (R := ZMod M)) hr₂
            simpa [Nat.cast_add, ZMod.natCast_zmod_val] using this
          have hr1 : r₁ = p.1 + (c : ZMod M) - p.2 - p.2 := by
            calc r₁ = ((p.2 + r₁) + (p.2 + r₁)) - p.2 - p.2 - r₁ := by ring
              _ = ((p.1 + r₁) + (c : ZMod M)) - p.2 - p.2 - r₁ := by rw [← hm1]
              _ = p.1 + (c : ZMod M) - p.2 - p.2 := by ring
          have hr2 : r₂ = p.1 + (c : ZMod M) - p.2 - p.2 := by
            calc r₂ = ((p.2 + r₂) + (p.2 + r₂)) - p.2 - p.2 - r₂ := by ring
              _ = ((p.1 + r₂) + (c : ZMod M)) - p.2 - p.2 - r₂ := by rw [← hm2]
              _ = p.1 + (c : ZMod M) - p.2 - p.2 := by ring
          exact hr1.trans hr2.symm
      _ = k ^ 2 := by rw [Finset.sum_const, Finset.card_product, smul_eq_mul, mul_one, sq]
  -- Swap sum for ordered triples T = S₀ ×ˢ (S₀ ×ˢ S₀)
  have hswap1 : ∑ r : ZMod M, (T.filter (pred1 r)).card =
      ∑ p ∈ T, (Finset.univ.filter (fun r : ZMod M => pred1 r p)).card := by
    simp_rw [Finset.card_filter]; exact Finset.sum_comm
  have hswap2 : ∑ r : ZMod M, (T.filter (pred2 r)).card =
      ∑ p ∈ T, (Finset.univ.filter (fun r : ZMod M => pred2 r p)).card := by
    simp_rw [Finset.card_filter]; exact Finset.sum_comm
  -- For each triple p = (s₁, s₂, s₃), pred1 r p forces r = r₀ + t and pred2 r p forces r = r₀ - t
  -- where r₀ = s₁ - s₂ - s₃.
  let r0 (p : ZMod M × ZMod M × ZMod M) : ZMod M := p.1 - p.2.1 - p.2.2
  have huniq1 : ∀ p ∈ T, (Finset.univ.filter (fun r : ZMod M => pred1 r p)).card ≤ 1 := by
    intro p _
    rw [Finset.card_le_one]
    intro r₁ hr₁ r₂ hr₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, pred1] at hr₁ hr₂
    have hm1 : (p.1 + r₁) + (t : ZMod M) = (p.2.1 + r₁) + (p.2.2 + r₁) := by
      have := congrArg (Nat.cast (R := ZMod M)) hr₁
      simpa [Nat.cast_add, ZMod.natCast_zmod_val] using this
    have hm2 : (p.1 + r₂) + (t : ZMod M) = (p.2.1 + r₂) + (p.2.2 + r₂) := by
      have := congrArg (Nat.cast (R := ZMod M)) hr₂
      simpa [Nat.cast_add, ZMod.natCast_zmod_val] using this
    have h1 : r₁ = r0 p + (t : ZMod M) := by
      simp only [r0]
      calc r₁ = ((p.2.1 + r₁) + (p.2.2 + r₁)) - p.2.1 - p.2.2 - r₁ := by ring
        _ = ((p.1 + r₁) + (t : ZMod M)) - p.2.1 - p.2.2 - r₁ := by rw [← hm1]
        _ = p.1 - p.2.1 - p.2.2 + (t : ZMod M) := by ring
    have h2 : r₂ = r0 p + (t : ZMod M) := by
      simp only [r0]
      calc r₂ = ((p.2.1 + r₂) + (p.2.2 + r₂)) - p.2.1 - p.2.2 - r₂ := by ring
        _ = ((p.1 + r₂) + (t : ZMod M)) - p.2.1 - p.2.2 - r₂ := by rw [← hm2]
        _ = p.1 - p.2.1 - p.2.2 + (t : ZMod M) := by ring
    exact h1.trans h2.symm
  have huniq2 : ∀ p ∈ T, (Finset.univ.filter (fun r : ZMod M => pred2 r p)).card ≤ 1 := by
    intro p _
    rw [Finset.card_le_one]
    intro r₁ hr₁ r₂ hr₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, pred2] at hr₁ hr₂
    have hm1 : (p.1 + r₁) + ((M - t : ℕ) : ZMod M) = (p.2.1 + r₁) + (p.2.2 + r₁) := by
      have := congrArg (Nat.cast (R := ZMod M)) hr₁
      simpa [Nat.cast_add, ZMod.natCast_zmod_val] using this
    have hm2 : (p.1 + r₂) + ((M - t : ℕ) : ZMod M) = (p.2.1 + r₂) + (p.2.2 + r₂) := by
      have := congrArg (Nat.cast (R := ZMod M)) hr₂
      simpa [Nat.cast_add, ZMod.natCast_zmod_val] using this
    have h1 : r₁ = r0 p + ((M - t : ℕ) : ZMod M) := by
      simp only [r0]
      calc r₁ = ((p.2.1 + r₁) + (p.2.2 + r₁)) - p.2.1 - p.2.2 - r₁ := by ring
        _ = ((p.1 + r₁) + ((M - t : ℕ) : ZMod M)) - p.2.1 - p.2.2 - r₁ := by rw [← hm1]
        _ = p.1 - p.2.1 - p.2.2 + ((M - t : ℕ) : ZMod M) := by ring
    have h2 : r₂ = r0 p + ((M - t : ℕ) : ZMod M) := by
      simp only [r0]
      calc r₂ = ((p.2.1 + r₂) + (p.2.2 + r₂)) - p.2.1 - p.2.2 - r₂ := by ring
        _ = ((p.1 + r₂) + ((M - t : ℕ) : ZMod M)) - p.2.1 - p.2.2 - r₂ := by rw [← hm2]
        _ = p.1 - p.2.1 - p.2.2 + ((M - t : ℕ) : ZMod M) := by ring
    exact h1.trans h2.symm
  -- Wrapping predicate: `isWrap p` iff at least one of y₁, y₂, y₃ is < t or ≥ M - t.
  let inW (y : ZMod M) : Prop := y.val < t ∨ M - t ≤ y.val
  let isWrap (p : ZMod M × ZMod M × ZMod M) : Prop :=
    inW (p.1 + r0 p) ∨ inW (p.2.1 + r0 p) ∨ inW (p.2.2 + r0 p)
  -- Key non-wrapping claim: if `¬ isWrap p`, then `pred1` and `pred2` CANNOT both hold!
  have hnonwrap : ∀ p ∈ T, ¬ isWrap p →
      (Finset.univ.filter (fun r : ZMod M => pred1 r p)).card +
      (Finset.univ.filter (fun r : ZMod M => pred2 r p)).card ≤ 1 := by
    intro p hp hnw
    by_contra hgt
    push Not at hgt
    have h1_le := huniq1 p hp
    have h2_le := huniq2 p hp
    have h1_pos : 0 < (Finset.univ.filter (fun r : ZMod M => pred1 r p)).card := by omega
    have h2_pos : 0 < (Finset.univ.filter (fun r : ZMod M => pred2 r p)).card := by omega
    rcases Finset.card_pos.mp h1_pos with ⟨r₁, hr₁⟩
    rcases Finset.card_pos.mp h2_pos with ⟨r₂, hr₂⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, pred1, pred2] at hr₁ hr₂
    have hr1_eq : r₁ = r0 p + (t : ZMod M) := by
      have hm1 : (p.1 + r₁) + (t : ZMod M) = (p.2.1 + r₁) + (p.2.2 + r₁) := by
        have := congrArg (Nat.cast (R := ZMod M)) hr₁
        simpa [Nat.cast_add, ZMod.natCast_zmod_val] using this
      simp only [r0]
      calc r₁ = ((p.2.1 + r₁) + (p.2.2 + r₁)) - p.2.1 - p.2.2 - r₁ := by ring
        _ = ((p.1 + r₁) + (t : ZMod M)) - p.2.1 - p.2.2 - r₁ := by rw [← hm1]
        _ = p.1 - p.2.1 - p.2.2 + (t : ZMod M) := by ring
    have hr2_eq : r₂ = r0 p + ((M - t : ℕ) : ZMod M) := by
      have hm2 : (p.1 + r₂) + ((M - t : ℕ) : ZMod M) = (p.2.1 + r₂) + (p.2.2 + r₂) := by
        have := congrArg (Nat.cast (R := ZMod M)) hr₂
        simpa [Nat.cast_add, ZMod.natCast_zmod_val] using this
      simp only [r0]
      calc r₂ = ((p.2.1 + r₂) + (p.2.2 + r₂)) - p.2.1 - p.2.2 - r₂ := by ring
        _ = ((p.1 + r₂) + ((M - t : ℕ) : ZMod M)) - p.2.1 - p.2.2 - r₂ := by rw [← hm2]
        _ = p.1 - p.2.1 - p.2.2 + ((M - t : ℕ) : ZMod M) := by ring
    -- Since ¬ isWrap p, for each y ∈ {y₁, y₂, y₃}, t ≤ y.val < M - t!
    have hval_add : ∀ y : ZMod M, ¬ inW y → (y + (t : ZMod M)).val = y.val + t := by
      intro y hy
      simp only [inW, not_or, not_lt, not_le] at hy
      have hlt : y.val + t < M := by omega
      have hcast : ((y.val + t : ℕ) : ZMod M) = y + (t : ZMod M) := by
        simp [Nat.cast_add]
      rw [← hcast, ZMod.val_natCast_of_lt hlt]
    have hval_sub : ∀ y : ZMod M, ¬ inW y → (y + ((M - t : ℕ) : ZMod M)).val = y.val - t := by
      intro y hy
      simp only [inW, not_or, not_lt, not_le] at hy
      have hlt : y.val - t < M := by omega
      have hcast : ((y.val - t : ℕ) : ZMod M) = y + ((M - t : ℕ) : ZMod M) := by
        have hsum : (y.val - t) + t = y.val := Nat.sub_add_cancel hy.1
        have htM : (M - t) + t = M := Nat.sub_add_cancel (by omega)
        have h1 : (((y.val - t) + t : ℕ) : ZMod M) = (y.val : ZMod M) := by rw [hsum]
        have h2 : (((M - t) + t : ℕ) : ZMod M) = (M : ZMod M) := by rw [htM]
        simp only [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self] at h1 h2
        calc ((y.val - t : ℕ) : ZMod M)
            = ((y.val - t : ℕ) : ZMod M) + (t : ZMod M) - (t : ZMod M) := by ring
          _ = y - (t : ZMod M) := by rw [h1]
          _ = y + (((M - t : ℕ) : ZMod M) + (t : ZMod M)) - (t : ZMod M) := by rw [h2, add_zero]
          _ = y + ((M - t : ℕ) : ZMod M) := by ring
      rw [← hcast, ZMod.val_natCast_of_lt hlt]
    simp only [isWrap, not_or] at hnw
    rcases hnw with ⟨hn1, hn2, hn3⟩
    have ha1 : (p.1 + r₁).val = (p.1 + r0 p).val + t := by
      rw [hr1_eq, ← add_assoc]; exact hval_add _ hn1
    have ha2 : (p.2.1 + r₁).val = (p.2.1 + r0 p).val + t := by
      rw [hr1_eq, ← add_assoc]; exact hval_add _ hn2
    have ha3 : (p.2.2 + r₁).val = (p.2.2 + r0 p).val + t := by
      rw [hr1_eq, ← add_assoc]; exact hval_add _ hn3
    have hb1 : (p.1 + r₂).val = (p.1 + r0 p).val - t := by
      rw [hr2_eq, ← add_assoc]; exact hval_sub _ hn1
    have hb2 : (p.2.1 + r₂).val = (p.2.1 + r0 p).val - t := by
      rw [hr2_eq, ← add_assoc]; exact hval_sub _ hn2
    have hb3 : (p.2.2 + r₂).val = (p.2.2 + r0 p).val - t := by
      rw [hr2_eq, ← add_assoc]; exact hval_sub _ hn3
    rw [ha1, ha2, ha3] at hr₁
    rw [hb1, hb2, hb3] at hr₂
    simp only [inW, not_or, not_lt, not_le] at hn1 hn2 hn3
    -- hr₁ says y₁ + 2t = y₂ + y₃ + 2t => y₁ = y₂ + y₃
    -- hr₂ says (y₁ - t) + (M - t) = (y₂ - t) + (y₃ - t) => y₁ + M = y₂ + y₃ => M = 0, contradiction!
    have hMpos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
    omega
  -- Count wrapping triples: |W| ≤ 2t
  let W : Finset (ZMod M) := Finset.univ.filter inW
  have hW_card : W.card ≤ 2 * t := by
    have hsub : W ⊆ (Finset.range t).image (fun i : ℕ => (i : ZMod M)) ∪
        (Finset.range t).image (fun i : ℕ => ((M - t + i : ℕ) : ZMod M)) := by
      intro y hy
      simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, inW, Finset.mem_union,
        Finset.mem_image, Finset.mem_range] at hy ⊢
      rcases hy with hlt | hge
      · left; exact ⟨y.val, hlt, ZMod.natCast_zmod_val y⟩
      · right
        refine ⟨y.val - (M - t), ?_, ?_⟩
        · have := ZMod.val_lt y; omega
        · have heq : M - t + (y.val - (M - t)) = y.val := by omega
          rw [heq, ZMod.natCast_zmod_val]
    calc W.card
        ≤ ((Finset.range t).image (fun i : ℕ => (i : ZMod M)) ∪
            (Finset.range t).image (fun i : ℕ => ((M - t + i : ℕ) : ZMod M))).card :=
          Finset.card_le_card hsub
      _ ≤ ((Finset.range t).image (fun i : ℕ => (i : ZMod M))).card +
            ((Finset.range t).image (fun i : ℕ => ((M - t + i : ℕ) : ZMod M))).card :=
          Finset.card_union_le _ _
      _ ≤ (Finset.range t).card + (Finset.range t).card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * t := by rw [Finset.card_range]; ring
  -- Bound triples with y₁ ∈ W by 4kt (≤ 2 * k * |W|)
  have hW1 : (T.filter (fun p => inW (p.1 + r0 p))).card ≤ 4 * k * t := by
    -- Fiber over (s₁, y₁) ∈ S₀ ×ˢ W
    have hcard : (T.filter (fun p => inW (p.1 + r0 p))).card ≤
        ∑ q ∈ S₀ ×ˢ W, (T.filter (fun p => p.1 = q.1 ∧ p.1 + r0 p = q.2)).card := by
      rw [← Finset.card_biUnion]
      · apply Finset.card_le_card
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_product, W,
          Finset.mem_univ, true_and] at hp ⊢
        exact ⟨(p.1, p.1 + r0 p), ⟨(Finset.mem_product.mp hp.1).1, hp.2⟩, hp.1, rfl, rfl⟩
      · intro q₁ _ q₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro p hp1 hp2
        simp only [Finset.mem_filter] at hp1 hp2
        exact hne (Prod.ext (hp1.2.1.symm.trans hp2.2.1) (hp1.2.2.symm.trans hp2.2.2))
    have hfib : ∀ q ∈ S₀ ×ˢ W, (T.filter (fun p => p.1 = q.1 ∧ p.1 + r0 p = q.2)).card ≤ 2 := by
      intro ⟨s₁, y₁⟩ _
      by_cases hne : (T.filter (fun p => p.1 = s₁ ∧ p.1 + r0 p = y₁)).Nonempty
      · rcases hne with ⟨⟨a₁, a₂, a₃⟩, ha⟩
        simp only [Finset.mem_filter, T, Finset.mem_product] at ha
        rcases ha with ⟨⟨ha₁, ha₂, ha₃⟩, rfl, hya⟩
        calc (T.filter (fun p => p.1 = a₁ ∧ p.1 + r0 p = y₁)).card
            ≤ ({(a₁, a₂, a₃), (a₁, a₃, a₂)} : Finset _).card := by
              apply Finset.card_le_card
              intro ⟨b₁, b₂, b₃⟩ hb
              simp only [Finset.mem_filter, T, Finset.mem_product, Finset.mem_insert,
                Finset.mem_singleton, Prod.mk.injEq] at hb ⊢
              rcases hb with ⟨⟨hb₁, hb₂, hb₃⟩, rfl, hyb⟩
              have hsum : b₂ + b₃ = a₂ + a₃ := by
                have h1 : b₁ + (b₁ - b₂ - b₃) = b₁ + (b₁ - a₂ - a₃) := hyb.trans hya.symm
                have h2 : b₁ - b₂ - b₃ = b₁ - a₂ - a₃ := add_left_cancel h1
                calc b₂ + b₃ = b₁ - (b₁ - b₂ - b₃) := by ring
                  _ = b₁ - (b₁ - a₂ - a₃) := by rw [h2]
                  _ = a₂ + a₃ := by ring
              rcases hS₀ b₂ hb₂ b₃ hb₃ a₂ ha₂ a₃ ha₃ hsum with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · left; exact ⟨rfl, rfl, rfl⟩
              · right; exact ⟨rfl, rfl, rfl⟩
          _ ≤ 2 := Finset.card_le_two
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega
    calc (T.filter (fun p => inW (p.1 + r0 p))).card
        ≤ ∑ _q ∈ S₀ ×ˢ W, 2 := hcard.trans (Finset.sum_le_sum hfib)
      _ = 2 * (k * W.card) := by rw [Finset.sum_const, Finset.card_product, smul_eq_mul, mul_comm]
      _ ≤ 2 * (k * (2 * t)) := by gcongr
      _ = 4 * k * t := by ring
  -- Bound triples with y₂ ∈ W by 2kt + k²
  have hW2 : (T.filter (fun p => inW (p.2.1 + r0 p))).card ≤ 2 * k * t + k ^ 2 := by
    -- Split into y₂ = 0 (at most k²) and y₂ ∈ W \ {0} (at most k * |W| ≤ 2kt)
    have hsplit : (T.filter (fun p => inW (p.2.1 + r0 p))).card ≤
        (T.filter (fun p => p.2.1 + r0 p = 0)).card +
        (T.filter (fun p => inW (p.2.1 + r0 p) ∧ p.2.1 + r0 p ≠ 0)).card := by
      have hsub : T.filter (fun p => inW (p.2.1 + r0 p)) ⊆
          T.filter (fun p => p.2.1 + r0 p = 0) ∪
          T.filter (fun p => inW (p.2.1 + r0 p) ∧ p.2.1 + r0 p ≠ 0) := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_union] at hp ⊢
        by_cases h0 : p.2.1 + r0 p = 0
        · left; exact ⟨hp.1, h0⟩
        · right; exact ⟨hp.1, hp.2, h0⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    -- Case y₂ = 0: p.2.1 + (p.1 - p.2.1 - p.2.2) = 0 <=> p.1 = p.2.2!
    have hzero : (T.filter (fun p => p.2.1 + r0 p = 0)).card ≤ k ^ 2 := by
      have hsub : T.filter (fun p => p.2.1 + r0 p = 0) ⊆
          (S₀ ×ˢ S₀).image (fun q => (q.1, q.2, q.1)) := by
        intro ⟨s₁, s₂, s₃⟩ hp
        simp only [Finset.mem_filter, T, Finset.mem_product, Finset.mem_image, r0] at hp ⊢
        rcases hp with ⟨⟨hs₁, hs₂, hs₃⟩, h0⟩
        have h13 : s₁ = s₃ := by
          calc s₁ = s₃ + (s₂ + (s₁ - s₂ - s₃)) := by ring
            _ = s₃ + 0 := by rw [h0]
            _ = s₃ := add_zero s₃
        exact ⟨(s₁, s₂), ⟨hs₁, hs₂⟩, by simp [h13]⟩
      calc (T.filter (fun p => p.2.1 + r0 p = 0)).card
          ≤ ((S₀ ×ˢ S₀).image (fun q => (q.1, q.2, q.1))).card := Finset.card_le_card hsub
        _ ≤ (S₀ ×ˢ S₀).card := Finset.card_image_le
        _ = k ^ 2 := by rw [Finset.card_product, sq]
    -- Case y₂ ∈ W, y₂ ≠ 0: fiber over (s₂, y₂) ∈ S₀ ×ˢ W has size ≤ 1!
    have hnz : (T.filter (fun p => inW (p.2.1 + r0 p) ∧ p.2.1 + r0 p ≠ 0)).card ≤ 2 * k * t := by
      have hcard : (T.filter (fun p => inW (p.2.1 + r0 p) ∧ p.2.1 + r0 p ≠ 0)).card ≤
          ∑ q ∈ S₀ ×ˢ W, (T.filter (fun p => p.2.1 = q.1 ∧ p.2.1 + r0 p = q.2 ∧ q.2 ≠ 0)).card := by
        rw [← Finset.card_biUnion]
        · apply Finset.card_le_card
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_product, W,
            Finset.mem_univ, true_and] at hp ⊢
          exact ⟨(p.2.1, p.2.1 + r0 p), ⟨(Finset.mem_product.mp (Finset.mem_product.mp hp.1).2).1, hp.2.1⟩,
            hp.1, rfl, rfl, hp.2.2⟩
        · intro q₁ _ q₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro p hp1 hp2
          simp only [Finset.mem_filter] at hp1 hp2
          exact hne (Prod.ext (hp1.2.1.symm.trans hp2.2.1) (hp1.2.2.1.symm.trans hp2.2.2.1))
      have hfib : ∀ q ∈ S₀ ×ˢ W,
          (T.filter (fun p => p.2.1 = q.1 ∧ p.2.1 + r0 p = q.2 ∧ q.2 ≠ 0)).card ≤ 1 := by
        intro ⟨s₂, y₂⟩ _
        rw [Finset.card_le_one]
        intro ⟨a₁, a₂, a₃⟩ ha ⟨b₁, b₂, b₃⟩ hb
        simp only [Finset.mem_filter, T, Finset.mem_product, r0] at ha hb
        rcases ha with ⟨⟨ha₁, ha₂, ha₃⟩, rfl, hya, hy0⟩
        rcases hb with ⟨⟨hb₁, hb₂, hb₃⟩, rfl, hyb, _⟩
        have hdiff : a₁ - a₃ = b₁ - b₃ := by
          have h1 : a₁ - a₃ = b₂ + (a₁ - b₂ - a₃) := by ring
          have h2 : b₁ - b₃ = b₂ + (b₁ - b₂ - b₃) := by ring
          rw [h1, h2, hya, hyb]
        have hsum : a₁ + b₃ = b₁ + a₃ := by
          calc a₁ + b₃ = (a₁ - a₃) + a₃ + b₃ := by ring
            _ = (b₁ - b₃) + a₃ + b₃ := by rw [hdiff]
            _ = b₁ + a₃ := by ring
        rcases hS₀ a₁ ha₁ b₃ hb₃ b₁ hb₁ a₃ ha₃ hsum with ⟨rfl, rfl⟩ | ⟨rfl, _⟩
        · rfl
        · exfalso; apply hy0
          calc y₂ = b₂ + (a₁ - b₂ - a₁) := hya.symm
            _ = 0 := by ring
      calc (T.filter (fun p => inW (p.2.1 + r0 p) ∧ p.2.1 + r0 p ≠ 0)).card
          ≤ ∑ _q ∈ S₀ ×ˢ W, 1 := hcard.trans (Finset.sum_le_sum hfib)
        _ = k * W.card := by rw [Finset.sum_const, Finset.card_product, smul_eq_mul, mul_one]
        _ ≤ k * (2 * t) := by gcongr
        _ = 2 * k * t := by ring
    omega
  -- Bound triples with y₃ ∈ W symmetrically by 2kt + k²
  have hW3 : (T.filter (fun p => inW (p.2.2 + r0 p))).card ≤ 2 * k * t + k ^ 2 := by
    have hbij : (T.filter (fun p => inW (p.2.2 + r0 p))).card =
        (T.filter (fun p => inW (p.2.1 + r0 p))).card := by
      apply Finset.card_bij (fun p _ => (p.1, p.2.2, p.2.1))
      · intro ⟨s₁, s₂, s₃⟩ hp
        simp only [Finset.mem_filter, T, Finset.mem_product, r0] at hp ⊢
        rcases hp with ⟨⟨hs₁, hs₂, hs₃⟩, h⟩
        refine ⟨⟨hs₁, hs₃, hs₂⟩, ?_⟩
        convert h using 2; ring
      · intro ⟨a₁, a₂, a₃⟩ _ ⟨b₁, b₂, b₃⟩ _ heq
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl, rfl⟩; rfl
      · intro ⟨s₁, s₂, s₃⟩ hp
        simp only [Finset.mem_filter, T, Finset.mem_product, r0] at hp ⊢
        rcases hp with ⟨⟨hs₁, hs₂, hs₃⟩, h⟩
        refine ⟨(s₁, s₃, s₂), ⟨⟨hs₁, hs₃, hs₂⟩, ?_⟩, rfl⟩
        convert h using 2; ring
    rw [hbij]; exact hW2
  -- Combine wrapping and non-wrapping triples
  have hwrap_card : (T.filter isWrap).card ≤ 8 * k * t + 2 * k ^ 2 := by
    have hsub : T.filter isWrap ⊆
        (T.filter (fun p => inW (p.1 + r0 p)) ∪ T.filter (fun p => inW (p.2.1 + r0 p))) ∪
        T.filter (fun p => inW (p.2.2 + r0 p)) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_union, isWrap] at hp ⊢
      rcases hp with ⟨hpT, h1 | h2 | h3⟩
      · left; left; exact ⟨hpT, h1⟩
      · left; right; exact ⟨hpT, h2⟩
      · right; exact ⟨hpT, h3⟩
    calc (T.filter isWrap).card
        ≤ ((T.filter (fun p => inW (p.1 + r0 p)) ∪ T.filter (fun p => inW (p.2.1 + r0 p))) ∪
            T.filter (fun p => inW (p.2.2 + r0 p))).card := Finset.card_le_card hsub
      _ ≤ (T.filter (fun p => inW (p.1 + r0 p))).card +
          (T.filter (fun p => inW (p.2.1 + r0 p))).card +
          (T.filter (fun p => inW (p.2.2 + r0 p))).card := by
            have := Finset.card_union_le
              (T.filter (fun p => inW (p.1 + r0 p)) ∪ T.filter (fun p => inW (p.2.1 + r0 p)))
              (T.filter (fun p => inW (p.2.2 + r0 p)))
            have := Finset.card_union_le
              (T.filter (fun p => inW (p.1 + r0 p)))
              (T.filter (fun p => inW (p.2.1 + r0 p)))
            omega
      _ ≤ 4 * k * t + (2 * k * t + k ^ 2) + (2 * k * t + k ^ 2) := by omega
      _ = 8 * k * t + 2 * k ^ 2 := by ring
  have hT_sum : (∑ r : ZMod M, (T.filter (pred1 r)).card) +
      (∑ r : ZMod M, (T.filter (pred2 r)).card) ≤ k ^ 3 + 2 * k ^ 2 + 8 * k * t := by
    rw [hswap1, hswap2, ← Finset.sum_add_distrib]
    calc ∑ p ∈ T, ((Finset.univ.filter (fun r : ZMod M => pred1 r p)).card +
            (Finset.univ.filter (fun r : ZMod M => pred2 r p)).card)
        ≤ ∑ p ∈ T, (1 + if isWrap p then 1 else 0) := by
          apply Finset.sum_le_sum
          intro p hp
          split_ifs with hw
          · have := huniq1 p hp; have := huniq2 p hp; omega
          · have := hnonwrap p hp hw; omega
      _ = T.card + (T.filter isWrap).card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_boole]
          simp
      _ = k ^ 3 + (T.filter isWrap).card := by
          simp [T, k, Finset.card_product, pow_succ, mul_assoc]
      _ ≤ k ^ 3 + (8 * k * t + 2 * k ^ 2) := by omega
      _ = k ^ 3 + 2 * k ^ 2 + 8 * k * t := by ring
  have hd1 := hdiag_bound t
  have hd2 := hdiag_bound (M - t)
  omega

end Erdos819
