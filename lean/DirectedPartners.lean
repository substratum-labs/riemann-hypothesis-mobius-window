import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- The values and the slope include the fixed sign from the outer row.
theorem directedTaylor {fd fe slope displacement w B : ℝ}
    (hw : 0 ≤ w) (hdirection : 0 ≤ slope * displacement)
    (htaylor : |fe - fd - slope * displacement| ≤ B) :
    w * (fd - fe) ≤ w * B := by
  have h : fd - fe ≤ B := by
    have hlow := (abs_le.mp htaylor).1
    linarith
  exact mul_le_mul_of_nonneg_left h hw

theorem sameShare {source donor w : ℝ} (hw' : w ≤ 1) :
    0 ≤ 1 - w ∧
    w * source - donor = w * (source - donor) - (1 - w) * donor := by
  constructor
  · linarith
  · ring

theorem directedDistinctPartners {Source Donor : Type*} [Finite Source]
    [DecidableEq Donor] (allowed : Source → Finset Donor)
    (hall : ∀ s : Finset Source, s.card ≤ (s.biUnion allowed).card) :
    ∃ partner : Source → Donor, Function.Injective partner ∧
      ∀ d, partner d ∈ allowed d :=
  (Finset.all_card_le_biUnion_card_iff_existsInjective' allowed).mp hall

example :
    (1024 : ℚ) * (1/10) / 2 > 40 ∧
    (1951 : ℚ)/100 < 20 ∧
    (1408 : ℚ)/100 - 1396/100 = 3/25 ∧
    (1 : ℚ)/10 < 3/25 ∧
    (83 : ℚ)/100 - 17/30 - (13/30)*(3/5) = 1/300 ∧
    (39 : ℚ)/100 < 1 - 3/5 ∧
    (3 : ℚ)/16 < 19/100 ∧
    (11 : ℚ)/20 < 551/1000 ∧
    (3 : ℚ)*(21/100) > 3/5 := by norm_num

example :
    (2 : ℚ)*(83/100)-1 = 33/50 ∧
    (17 : ℚ)/20 + (33/50)*(1499/20000) - 1499/10000 = 749567/1000000 ∧
    (749567 : ℚ)/1000000 < 3/4 ∧
    (17 : ℚ)/20 + (1/20)*(83/100) - 1499/10000 = 7416/10000 ∧
    (7 : ℚ)/10 + (3/20)*14 - 27*(19/250) = 187/250 := by norm_num
