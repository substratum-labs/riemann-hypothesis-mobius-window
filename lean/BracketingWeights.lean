import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

theorem weightedTaylor {l d u fl fd fu slope B H Z : ℝ}
    (hl : l < d) (hu : d < u) (hB : 0 ≤ B)
    (hdl : d - l ≤ 2 * H) (hud : u - d ≤ 2 * H)
    (tl : |fl - fd - slope * (l - d)| ≤ B * (d - l)^2 / Z^2)
    (tu : |fu - fd - slope * (u - d)| ≤ B * (u - d)^2 / Z^2) :
    let e := (u - d) / (u - l)
    0 ≤ e ∧ 0 ≤ 1 - e ∧
      e * (l - d) + (1 - e) * (u - d) = 0 ∧
      |-fd + e * fl + (1 - e) * fu| ≤ 4 * B * H^2 / Z^2 := by
  dsimp only
  let e := (u - d) / (u - l)
  have hp : 0 < u - l := by linarith
  have he : 0 ≤ e := div_nonneg (by linarith) hp.le
  have hc : 0 ≤ 1 - e := by
    have : e ≤ 1 := (div_le_iff₀ hp).2 (by linarith)
    linarith
  have moment : e * (l - d) + (1 - e) * (u - d) = 0 := by
    dsimp [e]
    field_simp
    ring
  change 0 ≤ e ∧ 0 ≤ 1 - e ∧ _ ∧ _
  refine ⟨he, hc, moment, ?_⟩
  have bound (x : ℝ) (hx : 0 ≤ x) (hxH : x ≤ 2 * H) :
      B * x^2 / Z^2 ≤ 4 * B * H^2 / Z^2 := by
    apply div_le_div_of_nonneg_right _ (sq_nonneg Z)
    have hs := mul_nonneg (show 0 ≤ 2 * H - x by linarith)
      (show 0 ≤ 2 * H + x by linarith)
    nlinarith [mul_nonneg hB hs]
  have identity : -fd + e * fl + (1 - e) * fu =
      e * (fl - fd - slope * (l - d)) +
        (1 - e) * (fu - fd - slope * (u - d)) := by
    linear_combination slope * moment
  rw [identity]
  calc
    _ ≤ _ := abs_add_le _ _
    _ ≤ e * (4 * B * H^2 / Z^2) + (1 - e) * (4 * B * H^2 / Z^2) := by
      rw [abs_mul, abs_mul, abs_of_nonneg he, abs_of_nonneg hc]
      exact add_le_add (mul_le_mul_of_nonneg_left (tl.trans (bound _ (by linarith) hdl)) he)
        (mul_le_mul_of_nonneg_left (tu.trans (bound _ (by linarith) hud)) hc)
    _ = _ := by ring

theorem fractionalDebit {e chi : ℝ} (he : 0 ≤ e) (hc : 0 ≤ 1-e)
    (hchi : 0 ≤ chi) (hchi' : chi ≤ 1) :
    0 ≤ e * chi ∧ e * chi ≤ chi ∧ e * chi ≤ 1 := by
  have h := mul_le_mul_of_nonneg_right (show e ≤ 1 by linarith) hchi
  have hupper : e * chi ≤ chi := by simpa only [one_mul] using h
  exact ⟨mul_nonneg he hchi, hupper, hupper.trans hchi'⟩

example :
    ((0.15 - 0.007 - 0.00005) / 2 : ℚ) = 0.071475 ∧
    (0.00532 : ℚ) * 0.075 < 0.0004 ∧
    (0.00560 : ℚ) * 0.071475 > 0.0004 ∧
    (0.15 - 0.00005 : ℚ) > 0.1499 ∧
    (0.15 : ℚ) < 0.152 ∧
    (0.05 : ℚ) < 0.071475 ∧ (0.075 : ℚ) < 0.076 ∧
    (0.225 : ℚ) < 17 / 75 ∧ (17 / 75 : ℚ) < 0.23 ∧
    (0.79 - 0.49 : ℚ) - (17 / 30) * (1 - 0.49) = 0.011 ∧
    (0.7 + 0.075 * (2 * 0.79 - 1) + 0.00005 : ℚ) = 0.74355 ∧
    (0.74355 : ℚ) < 0.75 ∧ (2 * 5.16 : ℚ) < 15.82 := by norm_num
