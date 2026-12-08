import Target
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-- The bit recording when the middle member of the complementary block is lower. -/
private def lowerBit (n : ℕ) : ℕ :=
  if n % 3 = 0 then 0
  else if n % 3 = 1 then 1 - lowerBit (n / 3)
  else 1 - lowerBit (2 * (n / 3) + 1)
termination_by n
decreasing_by all_goals omega

private theorem lowerBit_zero (i : ℕ) : lowerBit (3 * i) = 0 := by
  rw [lowerBit]
  have h : (3 * i) % 3 = 0 := by omega
  simp [h]

private theorem lowerBit_one (i : ℕ) : lowerBit (3 * i + 1) = 1 - lowerBit i := by
  rw [lowerBit]
  have h : (3 * i + 1) % 3 = 1 := by omega
  have hdiv : (3 * i + 1) / 3 = i := by omega
  simp [h, hdiv]

private theorem lowerBit_two (i : ℕ) :
    lowerBit (3 * i + 2) = 1 - lowerBit (2 * i + 1) := by
  rw [lowerBit]
  have h : (3 * i + 2) % 3 = 2 := by omega
  have hdiv : (3 * i + 2) / 3 = i := by omega
  simp [h, hdiv]

private theorem lowerBit_le (n : ℕ) : lowerBit n ≤ 1 := by
  rw [lowerBit]
  split
  · omega
  · split <;> omega

private theorem lowerBit_zero_of_mod (n : ℕ) (h : n % 3 = 0) : lowerBit n = 0 := by
  rw [lowerBit]
  simp [h]

private def canonicalA (n : ℕ) : ℕ := 4 * n + 2 + lowerBit n

private def canonicalB (n : ℕ) : ℕ :=
  if n % 3 = 0 then 4 * (n / 3) + 1
  else if n % 3 = 1 then 4 * (n / 3) + 3 - lowerBit (n / 3)
  else 4 * (n / 3) + 4

private theorem canonicalB_zero (i : ℕ) : canonicalB (3 * i) = 4 * i + 1 := by
  have h : (3 * i) % 3 = 0 := by omega
  have hdiv : (3 * i) / 3 = i := by omega
  simp [canonicalB, h, hdiv]

private theorem canonicalB_one (i : ℕ) :
    canonicalB (3 * i + 1) = 4 * i + 3 - lowerBit i := by
  have h : (3 * i + 1) % 3 = 1 := by omega
  have hdiv : (3 * i + 1) / 3 = i := by omega
  simp [canonicalB, h, hdiv]

private theorem canonicalB_two (i : ℕ) : canonicalB (3 * i + 2) = 4 * i + 4 := by
  have h : (3 * i + 2) % 3 = 2 := by omega
  have hdiv : (3 * i + 2) / 3 = i := by omega
  simp [canonicalB, h, hdiv]

private theorem canonicalB_block (n : ℕ) :
    4 * (n / 3) + 1 ≤ canonicalB n ∧ canonicalB n ≤ 4 * (n / 3) + 4 := by
  unfold canonicalB
  have hb := lowerBit_le (n / 3)
  split
  · omega
  · split <;> omega

private theorem canonical_equation (n : ℕ) :
    canonicalA n = canonicalB n + canonicalB (2 * n) := by
  have h : n = 3 * (n / 3) ∨ n = 3 * (n / 3) + 1 ∨ n = 3 * (n / 3) + 2 := by omega
  generalize n / 3 = i at h
  rcases h with h | h | h
  · rw [h, show 2 * (3 * i) = 3 * (2 * i) by omega]
    rw [canonicalA, lowerBit_zero, canonicalB_zero, canonicalB_zero]
    omega
  · rw [h, show 2 * (3 * i + 1) = 3 * (2 * i) + 2 by omega]
    rw [canonicalA, lowerBit_one, canonicalB_one, canonicalB_two]
    have hb := lowerBit_le i
    omega
  · rw [h, show 2 * (3 * i + 2) = 3 * (2 * i + 1) + 1 by omega]
    rw [canonicalA, lowerBit_two, canonicalB_two, canonicalB_one]
    have hb := lowerBit_le (2 * i + 1)
    omega

private theorem canonical_solution : KimberlingMoses18Solution canonicalA canonicalB where
  a_positive n := by unfold canonicalA; omega
  b_positive n := by have h := canonicalB_block n; omega
  a_increasing := by
    intro i j hij
    unfold canonicalA
    have hi := lowerBit_le i
    omega
  b_increasing := by
    intro i j hij
    have hi := canonicalB_block i
    have hj := canonicalB_block j
    by_cases h : i / 3 < j / 3
    · omega
    · have he : i / 3 = j / 3 := by omega
      have hb := lowerBit_le (j / 3)
      unfold canonicalB
      split <;> split <;> (try split) <;> (try split) <;> omega
  disjoint i j := by
    unfold canonicalA canonicalB
    have hi := lowerBit_le i
    have hj := lowerBit_le (j / 3)
    split
    · omega
    · split
      · by_cases h : i = j / 3
        · rw [h]
          omega
        · omega
      · omega
  covers x hx := by
    let i := (x - 1) / 4
    have h : x = 4 * i + 1 ∨ x = 4 * i + 2 ∨ x = 4 * i + 3 ∨ x = 4 * i + 4 := by
      dsimp [i]
      omega
    rcases h with h | h | h | h
    · exact Or.inr ⟨3 * i, (canonicalB_zero i).trans h.symm⟩
    · have hb := lowerBit_le i
      by_cases hzero : lowerBit i = 0
      · exact Or.inl ⟨i, by simp [canonicalA, hzero, h]⟩
      · exact Or.inr ⟨3 * i + 1, by rw [canonicalB_one]; omega⟩
    · have hb := lowerBit_le i
      by_cases hzero : lowerBit i = 0
      · exact Or.inr ⟨3 * i + 1, by rw [canonicalB_one]; omega⟩
      · exact Or.inl ⟨i, by unfold canonicalA; omega⟩
    · exact Or.inr ⟨3 * i + 2, (canonicalB_two i).trans h.symm⟩
  first_b := canonicalB_zero 0
  equation := canonical_equation

/-- At a first difference of two candidate complements, the smaller term
must be in the other sequence's A-range. Its advanced index is earlier. -/
private theorem not_b_lt_at_first_difference {a b c e : ℕ → ℕ}
    (hab : KimberlingMoses18Solution a b) (hce : KimberlingMoses18Solution c e)
    (n : ℕ) (hearlier : ∀ k, k < n → b k = e k) (hlt : b n < e n) : False := by
  rcases hce.covers (b n) (hab.b_positive n) with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hbefore : 2 * m < n := by
      by_contra! hn
      have hmono := hce.b_increasing.monotone hn
      have hpositive := hce.b_positive m
      have hsum := hce.equation m
      omega
    have heq₁ := hearlier m (by omega)
    have heq₂ := hearlier (2 * m) hbefore
    apply hab.disjoint m n
    rw [hab.equation, heq₁, heq₂, ← hce.equation, hm]
  · by_cases hmn : m < n
    · have heq := hearlier m hmn
      have hincr := hab.b_increasing hmn
      omega
    · have hmono := hce.b_increasing.monotone (show n ≤ m by omega)
      omega

private theorem b_unique {a b c e : ℕ → ℕ} (hab : KimberlingMoses18Solution a b)
    (hce : KimberlingMoses18Solution c e) : b = e := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have ih' : ∀ k, k < n → e k = b k := fun k hk => (ih k hk).symm
    have h₁ : ¬b n < e n := not_b_lt_at_first_difference hab hce n ih
    have h₂ : ¬e n < b n := not_b_lt_at_first_difference hce hab n ih'
    omega

private theorem lower_branch (i : ℕ) :
    canonicalB (3 * i + 1) = 4 * i + 2 ↔ lowerBit i = 1 := by
  rw [canonicalB_one]
  have h := lowerBit_le i
  omega

private theorem upper_branch (i : ℕ) (h : lowerBit i = 0) :
    canonicalB (3 * i + 1) ≠ 4 * i + 2 := by
  intro heq
  have hlow := (lower_branch i).1 heq
  omega

/-- Every interval of five successive indices contains a lower branch. -/
private theorem lower_in_five (n : ℕ) : ∃ k, n ≤ k ∧ k < n + 5 ∧ lowerBit k = 1 := by
  by_contra! h
  have hzero (k : ℕ) (hle : n ≤ k) (hlt : k < n + 5) : lowerBit k = 0 := by
    have hle₁ := lowerBit_le k
    have hne := h k hle hlt
    omega
  let i := n / 3
  have hbase : 3 * i ≤ n ∧ n ≤ 3 * i + 2 := by
    dsimp [i]
    omega
  by_cases hn : n ≤ 3 * i + 1
  · have h₁ := hzero (3 * i + 1) (by omega) (by omega)
    have h₂ := hzero (3 * i + 2) (by omega) (by omega)
    have h₃ := hzero (3 * (i + 1) + 1) (by omega) (by omega)
    rw [lowerBit_one] at h₁ h₃
    rw [lowerBit_two] at h₂
    have hmod : i % 3 = 1 := by
      by_contra hne
      rcases (show i % 3 = 0 ∨ (i + 1) % 3 = 0 by omega) with hi | hi
      · have := lowerBit_zero_of_mod i hi
        omega
      · have := lowerBit_zero_of_mod (i + 1) hi
        omega
    have := lowerBit_zero_of_mod (2 * i + 1) (by omega)
    omega
  · have h₁ := hzero (3 * i + 2) (by omega) (by omega)
    have h₂ := hzero (3 * (i + 1) + 1) (by omega) (by omega)
    have h₃ := hzero (3 * (i + 1) + 2) (by omega) (by omega)
    rw [lowerBit_two] at h₁ h₃
    rw [lowerBit_one] at h₂
    have hmod : i % 3 = 2 := by
      by_contra hne
      rcases (show i % 3 = 0 ∨ i % 3 = 1 by omega) with hi | hi
      · have := lowerBit_zero_of_mod (2 * (i + 1) + 1) (by omega)
        omega
      · have := lowerBit_zero_of_mod (2 * i + 1) (by omega)
        omega
    have := lowerBit_zero_of_mod (i + 1) (by omega)
    omega

private theorem canonical_gaps (d : ℕ) :
    kimberlingMoses18Gap canonicalB d ↔ 1 ≤ d ∧ d ≤ 5 := by
  constructor
  · rintro ⟨i, j, hij, _, _, hbetween, rfl⟩
    refine ⟨by omega, ?_⟩
    by_contra h
    obtain ⟨k, hki, hkj, hbit⟩ := lower_in_five (i + 1)
    exact hbetween k (by omega) (by omega) ((lower_branch k).2 hbit)
  · intro hd
    have cases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · refine ⟨13, 14, by decide, by rw [lower_branch]; norm_num [lowerBit],
        by rw [lower_branch]; norm_num [lowerBit], ?_, by decide⟩
      intro k h₁ h₂
      omega
    · refine ⟨5, 7, by decide, by rw [lower_branch]; norm_num [lowerBit],
        by rw [lower_branch]; norm_num [lowerBit], ?_, by decide⟩
      intro k h₁ h₂
      have hk : k = 6 := by omega
      subst k
      exact upper_branch 6 (by norm_num [lowerBit])
    · refine ⟨7, 10, by decide, by rw [lower_branch]; norm_num [lowerBit],
        by rw [lower_branch]; norm_num [lowerBit], ?_, by decide⟩
      intro k h₁ h₂
      interval_cases k <;> apply upper_branch <;> norm_num [lowerBit]
    · refine ⟨1, 5, by decide, by rw [lower_branch]; norm_num [lowerBit],
        by rw [lower_branch]; norm_num [lowerBit], ?_, by decide⟩
      intro k h₁ h₂
      interval_cases k <;> apply upper_branch <;> norm_num [lowerBit]
    · refine ⟨68, 73, by decide, by rw [lower_branch]; norm_num [lowerBit],
        by rw [lower_branch]; norm_num [lowerBit], ?_, by decide⟩
      intro k h₁ h₂
      interval_cases k <;> apply upper_branch <;> norm_num [lowerBit]

theorem wishpool_solution : wishpool_target_prop := by
  intro a b hab d
  rw [b_unique hab canonical_solution]
  exact canonical_gaps d
