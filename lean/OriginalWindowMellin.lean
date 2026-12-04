import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.LSeries.Dirichlet

namespace MobiusWindow

open MeasureTheory ArithmeticFunction

noncomputable def originalWindow (u : ℝ) : ℝ :=
  ∫ t in (1 : ℝ)..2, Real.exp (-u / t) / t

open Set in
private theorem original_window_hasMellin {s : ℂ} (hs : 0 < s.re) :
    HasMellin (fun u : ℝ => (originalWindow u : ℂ)) s
      (Complex.Gamma s * (((2 : ℂ) ^ s - 1) / s)) := by
  let U := Ioi (0 : ℝ)
  let T := Ioc (1 : ℝ) 2
  let F (u t : ℝ) : ℂ := (u : ℂ) ^ (s - 1) * (↑(Real.exp (-u / t) / t) : ℂ)
  let bound (u : ℝ) := u ^ (s.re - 1) * Real.exp (-u / 2)
  have hbound : IntegrableOn bound U := by
    have h := (integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ => Real.exp (-u) * u ^ (s.re - 1)) 0 (a := 1 / 2) (by norm_num)).2
      (by simpa using Real.GammaIntegral_convergent hs)
    refine IntegrableOn.congr_fun (h.const_mul (2 ^ (s.re - 1) : ℝ))
      (fun u hu => ?_) measurableSet_Ioi
    have hu' : 0 < u := hu
    dsimp [bound]
    rw [mul_left_comm, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2)
      (mul_nonneg (by norm_num) hu'.le)]
    rw [show 2 * (1 / 2 * u) = u by ring, show -(1 / 2 * u) = -u / 2 by ring, mul_comm]
  have hmajor : Integrable (fun p : ℝ × ℝ => bound p.1)
      ((volume.restrict U).prod (volume.restrict T)) := by
    simpa only [mul_one] using hbound.mul_prod (integrable_const (1 : ℝ) :
      Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict T))
  have hmeas : AEStronglyMeasurable (Function.uncurry F)
      ((volume.restrict U).prod (volume.restrict T)) := by
    rw [Measure.prod_restrict]
    refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioi.prod measurableSet_Ioc)
    have hu : ContinuousOn (fun p : ℝ × ℝ => (p.1 : ℂ) ^ (s - 1)) (U ×ˢ T) := by
      intro p hp
      exact (Complex.continuousAt_ofReal_cpow_const p.1 (s - 1)
        (Or.inr (ne_of_gt hp.1))).comp_continuousWithinAt continuous_fst.continuousWithinAt
    have ht : ContinuousOn (fun p : ℝ × ℝ => Real.exp (-p.1 / p.2) / p.2) (U ×ˢ T) := by
      have hne (p : ℝ × ℝ) (hp : p ∈ U ×ˢ T) : p.2 ≠ 0 :=
        (zero_lt_one.trans hp.2.1).ne'
      exact ((continuous_fst.continuousOn.neg.div continuous_snd.continuousOn hne).rexp).div
        continuous_snd.continuousOn hne
    exact hu.mul (Complex.continuous_ofReal.comp_continuousOn ht)
  have hF : Integrable (Function.uncurry F)
      ((volume.restrict U).prod (volume.restrict T)) := by
    refine hmajor.mono' hmeas ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioc :
      MeasurableSet (U ×ˢ T))] with p hp
    have hu : 0 < p.1 := hp.1
    have ht : 1 < p.2 := hp.2.1
    have ht' : p.2 ≤ 2 := hp.2.2
    have ht0 : 0 < p.2 := zero_lt_one.trans ht
    change ‖F p.1 p.2‖ ≤ bound p.1
    dsimp only [F, bound]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu, Complex.sub_re,
      Complex.one_re, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (Real.exp_pos _).le ht0.le)]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hu.le _)
    calc
      _ ≤ Real.exp (-p.1 / p.2) := div_le_self (Real.exp_pos _).le ht.le
      _ ≤ _ := Real.exp_le_exp.mpr (by
        simpa only [neg_div] using neg_le_neg (div_le_div_of_nonneg_left hu.le ht0 ht'))
  have h12 : (1 : ℝ) ≤ 2 := by norm_num
  have houter (u : ℝ) :
      (u : ℂ) ^ (s - 1) * (originalWindow u : ℂ) = ∫ t in T, F u t := by
    simp only [F, originalWindow, intervalIntegral.integral_of_le h12, integral_const_mul]
    exact congrArg ((u : ℂ) ^ (s - 1) * ·)
      (integral_complex_ofReal (μ := volume.restrict T)
        (f := fun t => Real.exp (-u / t) / t)).symm
  refine ⟨?_, ?_⟩
  · rw [MellinConvergent]
    simp only [smul_eq_mul, houter]
    exact hF.integral_prod_left
  have hinner (t : ℝ) (ht : t ∈ T) :
      (∫ u in U, F u t) = Complex.Gamma s * (t : ℂ) ^ (s - 1) := by
    have ht0 : 0 < t := zero_lt_one.trans ht.1
    calc
      _ = (∫ u in U, (u : ℂ) ^ (s - 1) * Complex.exp (-((↑(1 / t : ℝ) : ℂ) * u))) /
          (t : ℂ) := by
        rw [← integral_div]
        apply setIntegral_congr_fun measurableSet_Ioi
        intro u _
        simp only [F, Complex.ofReal_div, Complex.ofReal_exp, Complex.ofReal_neg, mul_div_assoc,
          Complex.ofReal_one]
        congr 3
        ring
      _ = Complex.Gamma s * (t : ℂ) ^ (s - 1) := by
        rw [Complex.integral_cpow_mul_exp_neg_mul_Ioi hs (one_div_pos.mpr ht0),
          Complex.ofReal_div, Complex.ofReal_one, one_div_one_div]
        have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
        rw [div_eq_mul_inv, mul_right_comm, ← Complex.cpow_neg_one, ← Complex.cpow_add _ _ htC,
          sub_eq_add_neg, mul_comm]
  calc
    mellin (fun u : ℝ => (originalWindow u : ℂ)) s = ∫ u in U, ∫ t in T, F u t := by
      simp only [mellin, smul_eq_mul, houter]
      rfl
    _ = ∫ t in T, ∫ u in U, F u t := integral_integral_swap hF
    _ = ∫ t in T, Complex.Gamma s * (t : ℂ) ^ (s - 1) :=
      setIntegral_congr_fun measurableSet_Ioc hinner
    _ = _ := by
      rw [integral_const_mul, ← intervalIntegral.integral_of_le h12, integral_cpow,
        sub_add_cancel, Complex.ofReal_one, Complex.one_cpow]
      · norm_num
      · exact Or.inl (by simpa only [Complex.sub_re, Complex.one_re, lt_sub_iff_add_lt,
          neg_add_cancel] using hs)


/-- The Mellin transform of the original window on the right half-plane. -/
theorem original_window_mellin {s : ℂ} (hs : 0 < s.re) :
    mellin (fun u : ℝ => (originalWindow u : ℂ)) s =
      Complex.Gamma s * (((2 : ℂ) ^ s - 1) / s) :=
  (original_window_hasMellin hs).2

/-- The original Mellin window factor has no zeros in the open right half-plane. -/
theorem original_window_mellin_ne_zero {s : ℂ} (hs : 0 < s.re) :
    mellin (fun u : ℝ => (originalWindow u : ℂ)) s ≠ 0 := by
  rw [original_window_mellin hs]
  have htwo : (2 : ℂ)^s ≠ 1 := by
    intro he
    have hn : ‖(2 : ℂ)^s‖ = 1 := by rw [he, norm_one]
    have hpos : 0 < (2 : ℝ) := by norm_num
    change ‖((2 : ℝ) : ℂ)^s‖ = 1 at hn
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos] at hn
    exact (Real.one_lt_rpow (by norm_num) hs).ne hn.symm
  exact mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos hs)
    (div_ne_zero (sub_ne_zero.mpr htwo) (Complex.ne_zero_of_re_pos hs))

noncomputable def smoothSum (f : ArithmeticFunction ℤ) (Y : ℝ) : ℝ :=
  ∑' n : ℕ, (f (n + 1) : ℝ) * originalWindow ((n + 1 : ℝ) / Y)

noncomputable def originalMöbius : ℝ → ℝ := smoothSum ArithmeticFunction.moebius

private theorem originalWindow_nonneg (u : ℝ) : 0 ≤ originalWindow u := by
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro t ht
  exact div_nonneg (Real.exp_pos _).le (zero_le_one.trans ht.1)

open Set in
private theorem originalWindow_integrand_le {u t : ℝ} (hu : 0 < u)
    (ht : t ∈ Icc (1 : ℝ) 2) : Real.exp (-u / t) / t ≤ Real.exp (-u / 2) := by
  have ht0 := zero_lt_one.trans_le ht.1
  calc
    _ ≤ Real.exp (-u / t) := div_le_self (Real.exp_pos _).le ht.1
    _ ≤ _ := Real.exp_le_exp.mpr (by
      simpa only [neg_div] using neg_le_neg (div_le_div_of_nonneg_left hu.le ht0 ht.2))

open Set in
private theorem originalWindow_integrand_continuousOn (u : ℝ) :
    ContinuousOn (fun t : ℝ => Real.exp (-u / t) / t) (Icc 1 2) := by
  have ht (t : ℝ) (h : t ∈ Icc (1 : ℝ) 2) : t ≠ 0 := (zero_lt_one.trans_le h.1).ne'
  exact ((continuousOn_const.div continuousOn_id ht).rexp).div continuousOn_id ht

private theorem originalWindow_le_exp {u : ℝ} (hu : 0 < u) :
    originalWindow u ≤ Real.exp (-u / 2) := by
  have h12 : (1 : ℝ) ≤ 2 := by norm_num
  calc
    _ ≤ ∫ _ in (1 : ℝ)..2, Real.exp (-u / 2) :=
      intervalIntegral.integral_mono_on h12
        ((originalWindow_integrand_continuousOn u).intervalIntegrable_of_Icc h12)
        (continuous_const.intervalIntegrable _ _) (fun _ ht => originalWindow_integrand_le hu ht)
    _ = _ := by norm_num [intervalIntegral.integral_const]

open Set in
private theorem originalWindow_continuousOn : ContinuousOn originalWindow (Ioi 0) := by
  change ContinuousOn (fun u : ℝ => ∫ t in (1 : ℝ)..2, Real.exp (-u / t) / t) (Ioi 0)
  simp_rw [intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
  apply MeasureTheory.continuousOn_of_dominated (bound := fun _ => (1 : ℝ))
  · intro u _
    exact ((originalWindow_integrand_continuousOn u).mono Ioc_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioc
  · intro u hu
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (1 : ℝ)) (b := 2))]
      with t ht
    have hu0 : 0 < u := hu
    have ht0 := zero_lt_one.trans ht.1
    rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le ht0.le)]
    exact (originalWindow_integrand_le hu (Ioc_subset_Icc_self ht)).trans
      (Real.exp_le_one_iff.mpr (by linarith))
  · exact integrable_const _
  · exact Filter.Eventually.of_forall fun t =>
      (((continuous_neg.div_const t).rexp).div_const t).continuousOn

open Set in
private theorem original_moebius_reciprocal_continuousOn :
    ContinuousOn (fun t : ℝ => (originalMöbius t⁻¹ : ℂ)) (Ioi 0) := by
  apply Complex.continuous_ofReal.comp_continuousOn
  intro t ht
  have ht0 : 0 < t := ht
  let f (n : ℕ) (x : ℝ) := (moebius (n + 1) : ℝ) * originalWindow ((n + 1 : ℝ) * x)
  have hf : ContinuousOn (fun x => ∑' n, f n x) (Ioi (t / 2)) := by
    let q := Real.exp (-t / 4)
    have hq : |q| < 1 := by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_lt_one_iff.mpr (by linarith)
    refine continuousOn_tsum (f := f) (u := fun n => q ^ (n + 1)) ?_
      ((summable_nat_add_iff 1).2 (summable_geometric_of_abs_lt_one hq)) ?_
    · intro n
      refine continuousOn_const.mul (originalWindow_continuousOn.comp
        (continuous_const.mul continuous_id).continuousOn ?_)
      intro x hx
      have hx0 : 0 < x := (half_pos ht0).trans hx
      change 0 < (n + 1 : ℝ) * x
      exact mul_pos (by positivity) hx0
    · intro n x hx
      have hx0 : 0 < x := (half_pos ht0).trans hx
      have hn : 0 < (n + 1 : ℝ) := by positivity
      have hw := originalWindow_nonneg ((n + 1 : ℝ) * x)
      have hc : |(moebius (n + 1) : ℝ)| ≤ 1 := by
        exact_mod_cast (abs_moebius_le_one (n := n + 1))
      dsimp only [f]
      rw [norm_mul, Real.norm_of_nonneg hw, Real.norm_eq_abs]
      calc
        _ ≤ originalWindow ((n + 1 : ℝ) * x) := mul_le_of_le_one_left hw hc
        _ ≤ Real.exp (-((n + 1 : ℝ) * x) / 2) := originalWindow_le_exp (mul_pos hn hx0)
        _ ≤ q ^ (n + 1) := by
          dsimp only [q]
          rw [← Real.exp_natCast_mul]
          apply Real.exp_le_exp.mpr
          push_cast
          have hx' : t / 2 ≤ x := hx.le
          nlinarith [mul_nonneg hn.le (sub_nonneg.mpr hx')]
  have hct := hf.continuousAt (Ioi_mem_nhds (show t / 2 < t by linarith))
  simpa only [f, originalMöbius, smoothSum, div_inv_eq_mul] using hct.continuousWithinAt

open scoped LSeries.notation in
private theorem lseries_moebius_eq_inv_zeta {s : ℂ} (hs : 1 < s.re) :
    LSeries (↗(ArithmeticFunction.moebius : ArithmeticFunction ℂ)) s = (riemannZeta s)⁻¹ := by
  have hζ : riemannZeta s * LSeries (↗(ArithmeticFunction.moebius : ArithmeticFunction ℂ)) s = 1 := by
    rw [← LSeries_one_eq_riemannZeta hs]
    exact LSeries_one_mul_Lseries_moebius hs
  calc
    _ = (riemannZeta s)⁻¹ * (riemannZeta s *
        LSeries (↗(ArithmeticFunction.moebius : ArithmeticFunction ℂ)) s) := by
      rw [← mul_assoc, inv_mul_cancel₀ (riemannZeta_ne_zero_of_one_lt_re hs), one_mul]
    _ = _ := by rw [hζ, mul_one]

open Set in
open scoped LSeries.notation in
private theorem original_moebius_hasMellin {s : ℂ} (hs : 1 < s.re) :
    HasMellin (fun t : ℝ => (originalMöbius t⁻¹ : ℂ)) s
      (Complex.Gamma s * ((2 : ℂ) ^ s - 1) / s / riemannZeta s) := by
  let a (n : ℕ) : ℝ := (n + 1 : ℕ)
  let c (n : ℕ) : ℂ := ArithmeticFunction.moebius (n + 1)
  let W (t : ℝ) : ℂ := originalWindow t
  let G (t : ℝ) : ℂ := (t : ℂ) ^ (s - 1) * W t
  let F (n : ℕ) (t : ℝ) : ℂ := (t : ℂ) ^ (s - 1) * (c n * W (a n * t))
  let K := ∫ t in Ioi (0 : ℝ), ‖G t‖
  have hK : 0 ≤ K := integral_nonneg fun _ => norm_nonneg _
  have ha (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have hc (n : ℕ) : ‖c n‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n + 1))
  have hW : MellinConvergent W s :=
    (original_window_hasMellin (zero_lt_one.trans hs)).1
  have hF (n : ℕ) : IntegrableOn (F n) (Ioi 0) := by
    simpa only [F, MellinConvergent, smul_eq_mul] using
      ((MellinConvergent.comp_mul_left (ha n)).2 hW).const_smul (c n)
  -- Rescale the weighted integrand so the integral of its norm has a p-series bound.
  have hscale (n : ℕ) (t : ℝ) :
      F n t = (c n * (a n : ℂ) ^ (-(s - 1))) * G (a n * t) := by
    dsimp [F, G]
    rw [Complex.ofReal_mul, Complex.ofReal_mul_cpow (ha n).le, Complex.cpow_neg]
    have hn : (a n : ℂ) ^ (s - 1) ≠ 0 :=
      fun h => (Complex.ofReal_ne_zero.mpr (ha n).ne') ((Complex.cpow_eq_zero_iff _ _).mp h).1
    calc
      _ = c n * ((a n : ℂ) ^ (s - 1))⁻¹ * (a n : ℂ) ^ (s - 1) *
          ((t : ℂ) ^ (s - 1) * W (a n * t)) := by rw [mul_assoc (c n), inv_mul_cancel₀ hn, mul_one]; ring
      _ = _ := by ring
  have hnorm (n : ℕ) :
      (∫ t in Ioi (0 : ℝ), ‖F n t‖) ≤ K * (a n) ^ (-s.re) := by
    calc
      _ = ‖c n‖ * ((a n) ^ (1 - s.re) * ((a n)⁻¹ * K)) := by
        simp_rw [hscale, norm_mul, integral_const_mul]
        rw [Complex.norm_cpow_eq_rpow_re_of_pos (ha n),
          Complex.neg_re, Complex.sub_re, Complex.one_re, neg_sub,
          integral_comp_mul_left_Ioi (fun t => ‖G t‖) 0 (ha n), mul_zero, smul_eq_mul, mul_assoc]
      _ = ‖c n‖ * (K * (a n) ^ (-s.re)) := by
        rw [← mul_assoc ((a n) ^ (1 - s.re)), ← Real.rpow_neg_one,
          ← Real.rpow_add (ha n), show 1 - s.re + -1 = -s.re by ring, mul_comm _ K]
      _ ≤ _ := mul_le_of_le_one_left (mul_nonneg hK (Real.rpow_nonneg (ha n).le _)) (hc n)
  have hsum : Summable (fun n => ∫ t in Ioi (0 : ℝ), ‖F n t‖) := by
    have hp : Summable (fun n => K * (a n) ^ (-s.re)) :=
      ((summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by linarith))).mul_left K
    exact hp.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) hnorm
  have hterm (n : ℕ) :
      (∫ t in Ioi (0 : ℝ), F n t) =
        mellin W s * LSeries.term (↗(ArithmeticFunction.moebius : ArithmeticFunction ℂ)) s (n + 1) := by
    change mellin (fun t => c n • W (a n * t)) s = _
    rw [mellin_const_smul, mellin_comp_mul_left W s (ha n),
      LSeries.term_of_ne_zero (Nat.succ_ne_zero n), ArithmeticFunction.intCoe_apply]
    simp only [smul_eq_mul, Complex.cpow_neg, a, c, Complex.ofReal_natCast, div_eq_mul_inv]
    ring
  have hdir : LSeriesSummable (↗(ArithmeticFunction.moebius : ArithmeticFunction ℂ)) s :=
    ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs
  have hL : (∑' n : ℕ, LSeries.term (↗(ArithmeticFunction.moebius : ArithmeticFunction ℂ)) s (n + 1)) =
      LSeries (↗(ArithmeticFunction.moebius : ArithmeticFunction ℂ)) s := by
    rw [LSeries, hdir.tsum_eq_zero_add]
    rw [LSeries.term_zero, zero_add]
  have hrewrite (t : ℝ) :
      (t : ℂ) ^ (s - 1) * (originalMöbius t⁻¹ : ℂ) = ∑' n, F n t := by
    simp only [F, W, c, a, originalMöbius, smoothSum, Complex.ofReal_tsum,
      Complex.ofReal_mul, Complex.ofReal_intCast, div_inv_eq_mul, tsum_mul_left]
    push_cast
    rfl
  refine ⟨?_, ?_⟩
  · rw [MellinConvergent]
    simp only [smul_eq_mul]
    refine ⟨((continuousOn_of_forall_continuousAt (fun t ht =>
      Complex.continuousAt_ofReal_cpow_const t (s - 1) (Or.inr (ne_of_gt ht)))).mul
      original_moebius_reciprocal_continuousOn).aestronglyMeasurable measurableSet_Ioi, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    simp only [hrewrite]
    calc
      _ ≤ ∫⁻ t in Ioi (0 : ℝ), ∑' n, ‖F n t‖ₑ :=
        lintegral_mono fun _ => eNorm_tsum_le_tsum_eNorm
      _ = ∑' n, ∫⁻ t in Ioi (0 : ℝ), ‖F n t‖ₑ :=
        lintegral_tsum fun n => (hF n).aestronglyMeasurable.eNorm
      _ = ENNReal.ofReal (∑' n, ∫ t in Ioi (0 : ℝ), ‖F n t‖) := by
        simp_rw [← ofReal_integral_norm_eq_lintegral_eNorm (hF _)]
        exact (ENNReal.ofReal_tsum_of_nonneg
          (fun _ => integral_nonneg fun _ => norm_nonneg _) hsum).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  calc
    mellin (fun t : ℝ => (originalMöbius t⁻¹ : ℂ)) s =
        ∫ t in Ioi (0 : ℝ), ∑' n, F n t := by
      simp only [mellin, smul_eq_mul, hrewrite]
    _ = ∑' n, ∫ t in Ioi (0 : ℝ), F n t :=
      (hasSum_integral_of_summable_integral_norm hF hsum).tsum_eq.symm
    _ = _ := by
      simp only [hterm]
      rw [tsum_mul_left, hL, lseries_moebius_eq_inv_zeta hs]
      change mellin (fun t : ℝ => (originalWindow t : ℂ)) s * _ = _
      rw [original_window_mellin (zero_lt_one.trans hs), ← mul_div_assoc]
      rfl

/-- The original Möbius sum is Mellin integrable on its half-plane of absolute convergence. -/
theorem original_moebius_mellin_convergent {s : ℂ} (hs : 1 < s.re) :
    MellinConvergent (fun t : ℝ => (originalMöbius t⁻¹ : ℂ)) s :=
  (original_moebius_hasMellin hs).1

/-- The Mellin transform of the original Möbius sum on its half-plane of absolute convergence. -/
theorem original_moebius_mellin {s : ℂ} (hs : 1 < s.re) :
    mellin (fun t : ℝ => (originalMöbius t⁻¹ : ℂ)) s =
      (Complex.Gamma s * ((2 : ℂ) ^ s - 1) / s) / riemannZeta s :=
  (original_moebius_hasMellin hs).2

open Set in
private theorem norm_gamma_le_real_gamma {s : ℂ} (hs : 0 < s.re) :
    ‖Complex.Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral, Real.Gamma_eq_integral hs]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  dsimp only
  rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.sub_re, Complex.one_re]

open scoped LSeries.notation in
private theorem norm_inv_riemannZeta_le_at_two {s : ℂ} (hs : s.re = 2) :
    ‖(riemannZeta s)⁻¹‖ ≤ ∑' n : ℕ, ‖LSeries.term 1 (2 : ℂ) n‖ := by
  have h : 1 < s.re := by rw [hs]; norm_num
  have hμ : Summable (LSeries.term (↗(moebius : ArithmeticFunction ℂ)) s) :=
    LSeriesSummable_moebius_iff.mpr h
  have h1 : Summable (LSeries.term 1 (2 : ℂ)) :=
    LSeriesSummable_one_iff.mpr (show 1 < (2 : ℂ).re by norm_num)
  rw [← lseries_moebius_eq_inv_zeta h, LSeries]
  refine (norm_tsum_le_tsum_norm hμ.norm).trans (hμ.norm.tsum_le_tsum ?_ h1.norm)
  intro n
  simp only [LSeries.norm_term_eq, hs, Complex.re_ofNat]
  split
  · exact le_rfl
  · refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    rw [Pi.one_apply, norm_one, ArithmeticFunction.intCoe_apply, Complex.norm_intCast]
    exact_mod_cast (abs_moebius_le_one (n := n))

private theorem original_moebius_symbol_verticalIntegrable :
    Complex.VerticalIntegrable
      (fun s => Complex.Gamma s * ((2 : ℂ) ^ s - 1) / s / riemannZeta s) 2 := by
  let z (t : ℝ) : ℂ := 2 + (t : ℂ) * Complex.I
  let C := ∑' n : ℕ, ‖LSeries.term 1 (2 : ℂ) n‖
  have hC : 0 ≤ C := tsum_nonneg fun _ => norm_nonneg _
  have hzre (t : ℝ) : (z t).re = 2 := by simp [z, Complex.mul_re]
  have hzpos (t : ℝ) : 0 < (z t).re := by rw [hzre]; norm_num
  have hz (t : ℝ) : z t ≠ 0 := Complex.ne_zero_of_re_pos (hzpos t)
  have hzeta (t : ℝ) : riemannZeta (z t) ≠ 0 :=
    riemannZeta_ne_zero_of_one_lt_re (by rw [hzre]; norm_num)
  have hzcont : Continuous z := by dsimp [z]; fun_prop
  change Integrable (fun t => Complex.Gamma (z t) * ((2 : ℂ) ^ z t - 1) /
    z t / riemannZeta (z t))
  refine (integrable_inv_one_add_sq.const_mul (10 * C)).mono' ?_ ?_
  · apply Continuous.aestronglyMeasurable
    apply continuous_iff_continuousAt.mpr
    intro t
    have hΓ : ContinuousAt (fun t => Complex.Gamma (z t)) t :=
      (Complex.continuousAt_Gamma _ (fun n h => by
        have hr := congrArg Complex.re h
        rw [hzre] at hr
        simp only [Complex.neg_re, Complex.natCast_re] at hr
        exact (by linarith [Nat.cast_nonneg (α := ℝ) n] : False))).comp hzcont.continuousAt
    have hζ : ContinuousAt (fun t => riemannZeta (z t)) t :=
      (differentiableAt_riemannZeta (fun h => by
        have hr := congrArg Complex.re h
        rw [hzre, Complex.one_re] at hr
        norm_num at hr)).continuousAt.comp hzcont.continuousAt
    have hpow := (continuous_const_cpow' (by norm_num : (2 : ℂ) ≠ 0)).comp hzcont
    exact (((hΓ.mul (hpow.continuousAt.sub continuousAt_const)).div hzcont.continuousAt
      (hz t)).div hζ (hzeta t))
  · filter_upwards with t
    have hΓ := norm_gamma_le_real_gamma (s := z t + 1) (by
      norm_num [Complex.add_re, hzre])
    rw [Complex.add_re, hzre, Complex.one_re, show (2 : ℝ) + 1 = (2 : ℕ) + 1 by norm_num,
      Real.Gamma_nat_eq_factorial] at hΓ
    norm_num at hΓ
    have hpow : ‖(2 : ℂ) ^ z t - 1‖ ≤ 5 := by
      refine (norm_sub_le _ _).trans ?_
      change ‖((2 : ℝ) : ℂ) ^ z t‖ + ‖(1 : ℂ)‖ ≤ 5
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2), hzre,
        Real.rpow_two, norm_one]
      norm_num
    have hΓeq : Complex.Gamma (z t) = Complex.Gamma (z t + 1) / z t := by
      rw [Complex.Gamma_add_one _ (hz t), mul_comm, mul_div_cancel_right₀ _ (hz t)]
    have hsq : ‖z t‖ ^ 2 = 4 + t ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hzre]
      simp [z, Complex.mul_im, pow_two]
      ring
    have hinv := norm_inv_riemannZeta_le_at_two (hzre t)
    calc
      _ = ‖Complex.Gamma (z t + 1)‖ * ‖(2 : ℂ) ^ z t - 1‖ *
          ‖(riemannZeta (z t))⁻¹‖ / (4 + t ^ 2) := by
        rw [hΓeq, div_eq_mul_inv _ (riemannZeta _), norm_mul, norm_div, norm_mul, norm_div,
          ← hsq]
        ring
      _ ≤ (10 * C) / (4 + t ^ 2) := by
        rw [← show (2 : ℝ) * 5 = 10 by norm_num]
        change _ ≤ C at hinv
        gcongr
      _ ≤ (10 * C) * (1 + t ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

open Set in
/-- Mellin inversion for the original Möbius window on the initial line `Re s = 2`. -/
theorem original_moebius_mellin_inversion {Y : ℝ} (hY : 0 < Y) :
    mellinInv 2 (fun s => Complex.Gamma s * ((2 : ℂ) ^ s - 1) / s / riemannZeta s) Y⁻¹ =
      (originalMöbius Y : ℂ) := by
  have hline (t : ℝ) : 1 < ((2 : ℂ) + (t : ℂ) * Complex.I).re := by
    norm_num [Complex.mul_re]
  have hsymbol (t : ℝ) := original_moebius_mellin (hline t)
  have hvertical : Complex.VerticalIntegrable
      (mellin (fun t : ℝ => (originalMöbius t⁻¹ : ℂ))) 2 := by
    simpa only [Complex.VerticalIntegrable, Complex.ofReal_ofNat,
      hsymbol] using
      original_moebius_symbol_verticalIntegrable
  calc
    _ = mellinInv 2 (mellin (fun t : ℝ => (originalMöbius t⁻¹ : ℂ))) Y⁻¹ := by
      simp only [mellinInv, Complex.ofReal_ofNat, hsymbol]
    _ = _ := by
      simpa only [inv_inv] using mellinInv_mellin_eq 2
        (fun t : ℝ => (originalMöbius t⁻¹ : ℂ)) (inv_pos.mpr hY)
        (original_moebius_mellin_convergent (by norm_num)) hvertical
        (original_moebius_reciprocal_continuousOn.continuousAt
          (Ioi_mem_nhds (inv_pos.mpr hY)))

#print axioms original_moebius_mellin_inversion

end MobiusWindow
