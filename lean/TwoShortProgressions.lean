import Mathlib

example {q s z j : ℕ} (A : ℕ) (hq : q ∣ z) (hs : s ∣ j) :
    Nat.lcm q s ∣ A * z * j := by
  apply Nat.lcm_dvd
  · obtain ⟨b, rfl⟩ := hq
    exact ⟨A * b * j, by ring⟩
  · obtain ⟨d, rfl⟩ := hs
    exact ⟨A * z * d, by ring⟩

example (A q s b d : ℕ) : A * (q * b) * (s * d) = A * q * s * b * d := by
  ring

example :
    (2 : ℚ) / (5 * 10^7) * 900^2 > 51 / 2000 ∧
    (775 / 1000 : ℚ) + 1 / 10^8 - 20 * (19 / 10000) < 3 / 4 ∧
    (775 / 1000 : ℚ) + 1 / 10^8 + 1 / 10^5 -
        (2505 / 100000 : ℚ) * (1 - 1 / 10^5) < 3 / 4 := by norm_num

example {q s z j : ℕ} (A : ℕ) (hq : q ∣ z) (hs : s ∣ j) :
    q * s ∣ A * z * j := by
  obtain ⟨b, rfl⟩ := hq
  obtain ⟨d, rfl⟩ := hs
  exact ⟨A * b * d, by ring⟩

example : (775 / 1000 : ℚ) + 1 / 10^8 + 2 / 10^5 - 2 * (126 / 10000) < 3 / 4 := by
  norm_num
