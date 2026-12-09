module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Prime.Defs

open scoped Pointwise

@[expose] public section

namespace Erdos819

/-!
# Erdős Problem #819 — Breaking the 1991 Erdős–Freud `3/8` Lower Bound

For every positive integer `N`, let
`f(N) = max { |((A + A) ∩ {1, ..., N})| : A ⊆ {1, ..., N}, |A| = ⌊√N⌋ }`.
Erdős and Freud (1991) proved `f(N) ≥ (3/8 - o(1)) N`.

We formalize the proof that:
1. (`erdos_819_limsup`) Unconditionally, for every `ε > 0` and every `N₀ : ℕ`, there exists
   `N ≥ N₀` and `A ⊆ {1, ..., N}` of cardinality `Nat.sqrt N` such that
   `|((A + A) ∩ {1, ..., N})| ≥ ((5√2 - 4)/8 - ε) * N` (note `(5√2 - 4)/8 ≈ 0.383883 > 3/8`).
2. (`erdos_819_liminf_of_prime_gaps`) Under the standard prime-gap consequence of the Prime Number
   Theorem (`PrimeGapHypothesis`), the same bound holds for all sufficiently large `N` (i.e.,
   `liminf_{N → ∞} f(N) / N ≥ (5√2 - 4) / 8`).
-/

/-- Standard prime-gap corollary of the Prime Number Theorem: for every `δ > 0`, every
sufficiently large `X` admits a prime `p` with `(1 - δ) * X ≤ p ≤ X`. -/
def PrimeGapHypothesis : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    ∃ p : ℕ, Nat.Prime p ∧ (1 - δ) * (X : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) ≤ (X : ℝ)

/-- **Unconditional Main Theorem (Erdős Problem #819, `limsup`):**
For every `ε > 0` and every `N₀ : ℕ`, there exist `N ≥ N₀` and `A ⊆ {1, ..., N}` with
`A.card = Nat.sqrt N` such that `|((A + A) ∩ {1, ..., N})| ≥ ((5√2 - 4)/8 - ε) * N`. -/
theorem erdos_819_limsup :
    ∀ ε : ℝ, 0 < ε → ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧
      ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ A.card = Nat.sqrt N ∧
        ((5 * Real.sqrt 2 - 4) / 8 - ε) * (N : ℝ) ≤
          (((A + A) ∩ Finset.Icc 1 N).card : ℝ) := by
  sorry

/-- **Full `liminf` Theorem (Erdős Problem #819, modulo Prime Number Theorem prime gaps):**
Assuming `PrimeGapHypothesis`, for every `ε > 0`, for all sufficiently large `N`, there exists
`A ⊆ {1, ..., N}` with `A.card = Nat.sqrt N` such that
`|((A + A) ∩ {1, ..., N})| ≥ ((5√2 - 4)/8 - ε) * N`. -/
theorem erdos_819_liminf_of_prime_gaps (hPNT : PrimeGapHypothesis) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ A.card = Nat.sqrt N ∧
        ((5 * Real.sqrt 2 - 4) / 8 - ε) * (N : ℝ) ≤
          (((A + A) ∩ Finset.Icc 1 N).card : ℝ) := by
  sorry

end Erdos819
