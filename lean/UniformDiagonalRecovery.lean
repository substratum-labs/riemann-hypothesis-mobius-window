import Mathlib

example (C F E x y : ℝ) (hE : E ≠ 0)
    (band : C + F + 2*E = 75/1000)
    (hx : x = (C-F)/E) (hy : y = (2*E+F-39/1000)/E) :
    x + 2*y = 2 - (3/1000)/E := by
  rw [hx, hy]
  field_simp
  linarith

example (x y : ℚ) (hx : x ≤ 1) (h : x + 2*y ≤ 1762/1000) :
    2 - x - y - 4/50 ≥ 539/1000 := by linarith

example (E : ℚ) (hE : E ≤ 1255/100000) (hpos : 0 < E) :
    (46/100 : ℚ) + (146/100000)/E > 53/100 := by
  have h : (7/100 : ℚ) < (146/100000)/E :=
    (lt_div_iff₀ hpos).2 (by nlinarith)
  linarith

example :
    (1 : ℚ) - (8/100000) / (2/10000) - 2/50 = 56/100 ∧
    2 * (53/100 : ℚ) > 103/100 ∧
    (2 - 1/50 : ℚ) * (1255/100000) = 24849/1000000 ∧
    (8/100000 : ℚ)^2 / (2/10^7) > 3/100 := by norm_num

example (gamma omega E : ℚ) (hgamma : 347/1000 ≤ gamma)
    (homega : omega ≤ 16/100) (hE : E ≤ 1255/100000) (hpos : 0 < E) :
    1619/10000 ≤ gamma - omega - 2*E ∧
      1 < (gamma-omega-E)/(gamma-omega-2*E) := by
  have hden : 0 < gamma-omega-2*E := by linarith
  constructor
  · linarith
  · apply (lt_div_iff₀ hden).2
    linarith

example (C F beta E x y : ℝ) (hE : E ≠ 0)
    (band : C + F + 2*beta + 2*E = 75/1000)
    (hx : x = (C-F-beta)/E) (hy : y = (2*E+beta+F-39/1000)/E) :
    x + 2*y = 2 - (3/1000+beta)/E := by
  rw [hx, hy]
  field_simp
  linarith

example (beta E : ℚ) (hb : 0 ≤ beta) (h : beta + E ≤ 1255/100000) :
    beta + (2 - 1/50)*E ≤ 24849/1000000 := by linarith

example (C F beta E xi r x y : ℝ) (hE : E ≠ 0)
    (band : C + F + 2*beta + 2*E + 2*xi = 75/1000-r/2)
    (hx : x = (C-F-beta-xi)/E) (hy : y = (2*E+beta+xi+F-39/1000)/E) :
    x + 2*y = 2 - (3/1000+beta+xi+r/2)/E := by
  rw [hx, hy]
  field_simp
  linarith

example : (775/1000 : ℚ) + 1/10^8 + 1/10^5 - (5/2)*(101/10000) < 3/4 := by
  norm_num
