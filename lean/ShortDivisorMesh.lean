import Mathlib

example (weight cutoff : ℝ) :
    weight * cutoff + weight * (1 - cutoff) = weight := by ring

example {q z : ℕ} (P : ℕ) (grid : q ∣ z) : q ∣ P * z := by
  obtain ⟨k, rfl⟩ := grid
  exact ⟨P * k, by ring⟩

example :
    (775 / 1000 : ℚ) + 1 / 10^8 + 1 / 10^5
        - (2505 / 100000 : ℚ) * (1 - 1 / 10^5) < 3 / 4 ∧
    (75 / 1000000 : ℚ)^2 / (2 / 10^7) > 27 / 1000 ∧
    (2518 / 100000 : ℚ) - 75 / 1000000 > 2509 / 100000 ∧
    (775 / 1000 : ℚ) + 1 / 10^8
        - 800 * ((2509 - 2505 : ℚ) / 100000) < 3 / 4 ∧
    (2 : ℚ) / (5 * 10^7) * 900^2 > 51 / 2000 ∧
    (2518 / 100000 : ℚ) + 75 / 1000000 + 8 / 100000 = 25335 / 1000000 := by
  norm_num
