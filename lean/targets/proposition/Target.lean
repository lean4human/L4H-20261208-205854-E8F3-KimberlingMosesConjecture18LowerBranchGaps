import Mathlib.Order.Monotone.Basic

/-- The zero-indexed complementary sequences for the equation in §5. -/
structure KimberlingMoses18Solution (a b : ℕ → ℕ) : Prop where
  a_positive : ∀ n, 0 < a n
  b_positive : ∀ n, 0 < b n
  a_increasing : StrictMono a
  b_increasing : StrictMono b
  disjoint : ∀ i j, a i ≠ b j
  covers : ∀ x, 0 < x → (∃ i, a i = x) ∨ (∃ j, b j = x)
  first_b : b 0 = 1
  equation : ∀ n, a n = b n + b (2 * n)

/-- A gap between consecutive indices with `b (3 * i + 1) = 4 * i + 2`. -/
def kimberlingMoses18Gap (b : ℕ → ℕ) (d : ℕ) : Prop :=
  ∃ i j : ℕ, i < j ∧ b (3 * i + 1) = 4 * i + 2 ∧ b (3 * j + 1) = 4 * j + 2 ∧
    (∀ k : ℕ, i < k → k < j → b (3 * k + 1) ≠ 4 * k + 2) ∧ j - i = d

/-- Kimberling and Moses, Conjecture 18, §5, printed p. 15. -/
def wishpool_target_prop : Prop :=
  ∀ a b : ℕ → ℕ, KimberlingMoses18Solution a b →
    ∀ d : ℕ, kimberlingMoses18Gap b d ↔ 1 ≤ d ∧ d ≤ 5
