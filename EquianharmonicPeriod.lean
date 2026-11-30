/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import WeierstrassAxis
import EquianharmonicBeta
import SectorHarmonicCoefficients
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

noncomputable section
namespace SphericalLogEnergy.Triangular
open Real Set Filter Topology Sector

def halfValue := realP (spacing/2)
def periodCoordinate (x : ℝ) := (halfValue/realP x)^3
def periodSlope (x : ℝ) := -3*periodCoordinate x*realP' x/realP x

private theorem spacing_pos : 0 < spacing := by unfold spacing; positivity

theorem g₃_positive : 0 < periods.g₃.re := by
  have h := (lattice_harmonics_enclosed (0:Fin 12)).1
  change ((5716795496353103/9007199254740992:ℚ):ℝ) ≤ (harmonicSum 6).re/6 at h
  rw [PeriodPair.g₃,periods_G]
  norm_num [Complex.mul_re] at h ⊢
  linarith

theorem halfValue_cube : 4*halfValue^3 = periods.g₃.re := by
  change 4*realP (spacing/2)^3 = _
  have h := congrArg Complex.re halfPeriod_cube
  change (4*periods.weierstrassP ((spacing:ℂ)/2)^3).re = _ at h
  have ha : ((spacing/2:ℝ):ℂ) = (spacing:ℂ)/2 := by push_cast; rfl
  rw [← ha,← realP_coe] at h
  simpa only [← Complex.ofReal_pow,← Complex.ofReal_ofNat,← Complex.ofReal_mul,Complex.ofReal_re] using h

theorem halfValue_pos : 0 < halfValue := by
  have h : 0 < 4*halfValue^3 := halfValue_cube ▸ g₃_positive
  by_contra! e
  linarith [show halfValue^3 ≤ 0 by simpa only [pow_succ] using mul_nonpos_of_nonneg_of_nonpos (sq_nonneg halfValue) e]

theorem realP'_sq {x : ℝ} (hx : 0 < x) (hxa : x < spacing) :
    (realP' x)^2 = 4*(realP x)^3-4*halfValue^3 := by
  have h := congrArg Complex.re (weierstrass_equianharmonic (real_not_lattice hx hxa))
  rw [← realP'_coe,← realP_coe,← Complex.ofReal_pow,← Complex.ofReal_pow,
    ← Complex.ofReal_ofNat,← Complex.ofReal_mul,Complex.sub_re] at h
  simpa only [Complex.ofReal_re,halfValue_cube] using h

theorem realP_pos {x : ℝ} (hx : 0 < x) (hxa : x < spacing) : 0 < realP x := by
  have h := realP'_sq hx hxa
  by_contra! hn
  have hm : realP x^3 ≤ 0 := by simpa [pow_succ] using mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (realP x)) hn
  nlinarith only [h,hm,sq_nonneg (realP' x),pow_pos halfValue_pos 3]

theorem realP'_negative {x : ℝ} (hx : 0 < x) (hxa : x < spacing/2) : realP' x < 0 := by
  have hm : StrictMonoOn realP' (Ioo 0 spacing) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo 0 spacing)
    · exact fun y hy => (hasDerivAt_realP' hy.1 hy.2).continuousAt.continuousWithinAt
    · intro y hy
      have h := interior_subset hy
      rw [(hasDerivAt_realP' h.1 h.2).deriv]
      positivity [realP_pos h.1 h.2]
  have h := hm (show x ∈ Ioo 0 spacing from ⟨hx,by linarith [spacing_pos]⟩)
    (show spacing/2 ∈ Ioo 0 spacing by constructor <;> linarith [spacing_pos]) hxa
  have e : realP' (spacing/2) = 0 := by
    unfold realP'
    push_cast
    exact congrArg Complex.re halfPeriod_critical
  rwa [e] at h

private theorem coordinate_zero : periodCoordinate 0 = 0 := by
  simp [periodCoordinate,realP,periods.weierstrassP_zero]

private theorem coordinate_half : periodCoordinate (spacing/2) = 1 := by
  change (halfValue/halfValue)^3 = 1
  simp [halfValue_pos.ne']

private theorem coordinate_continuous_zero : ContinuousAt periodCoordinate 0 := by
  have ho := periods.order_weierstrassP 0 (zero_mem _)
  have hn : meromorphicOrderAt periods.weierstrassP 0 < 0 := calc
    _ = ((-2:ℤ):WithTop ℤ) := by simpa using ho
    _ < ((0:ℤ):WithTop ℤ) := WithTop.coe_lt_coe.mpr (by decide)
  have hlim := tendsto_cobounded_of_meromorphicOrderAt_neg hn
  have hi : ContinuousAt (fun z : ℂ => (periods.weierstrassP z)⁻¹) 0 := by
    rw [continuousAt_iff_punctured_nhds]
    simpa only [Function.comp_def,periods.weierstrassP_zero,inv_zero] using tendsto_inv₀_cobounded.comp hlim
  have haux : ContinuousAt (fun t : ℝ => (periods.weierstrassP (t:ℂ))⁻¹) 0 :=
    ContinuousAt.comp (f:=Complex.ofReal) (g:=fun z : ℂ => (periods.weierstrassP z)⁻¹)
      (x:=(0:ℝ)) (by simpa using hi) Complex.continuous_ofReal.continuousAt
  have hr := ContinuousAt.comp (f:=fun t : ℝ => (periods.weierstrassP (t:ℂ))⁻¹)
    (g:=Complex.re) Complex.continuous_re.continuousAt haux
  have hc : ContinuousAt (fun x : ℝ => (realP x)⁻¹) 0 := by
    simpa only [Function.comp_def,← realP_coe,← Complex.ofReal_inv,Complex.ofReal_re] using hr
  unfold periodCoordinate
  simp only [div_eq_mul_inv]
  exact (continuousAt_const.mul hc).pow 3

private theorem coordinate_deriv {x : ℝ} (hx : 0 < x) (hxa : x < spacing) :
    HasDerivAt periodCoordinate (periodSlope x) x := by
  have h := ((hasDerivAt_const x halfValue).div (hasDerivAt_realP hx hxa) (realP_pos hx hxa).ne').pow 3
  apply h.congr_deriv
  dsimp [periodSlope,periodCoordinate]
  ring

private theorem slope_pos {x : ℝ} (hx : 0 < x) (hxa : x < spacing/2) : 0 < periodSlope x := by
  have hp := realP_pos hx (by linarith [spacing_pos])
  have hn := realP'_negative hx hxa
  unfold periodSlope periodCoordinate
  have hv : 0 < halfValue/realP x := div_pos halfValue_pos hp
  exact div_pos (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (by norm_num) (pow_pos hv 3)) hn) hp

private theorem density_sq {v : ℝ} (hv : 0 < v) (h₁ : v^3 < 1) :
    (periodDensity (v^3))^2 = 1/(v^5*(1-v^3)) := by
  have hA : ((v^3)^(-(5/6):ℝ))^2 = (v^5)⁻¹ := by
    rw [← rpow_natCast _ 2,← rpow_mul (pow_nonneg hv.le _),← rpow_natCast v 3,← rpow_mul hv.le]
    norm_num [rpow_neg hv.le]
  have hB : ((1-v^3)^(-(1/2):ℝ))^2 = (1-v^3)⁻¹ := by
    rw [← rpow_natCast _ 2,← rpow_mul (sub_nonneg.mpr h₁.le)]
    norm_num [rpow_neg (sub_nonneg.mpr h₁.le)]
  rw [periodDensity,mul_pow,hA,hB]
  simp only [one_div,mul_inv_rev,mul_comm]

private theorem period_substitution {x : ℝ} (hx : 0 < x) (hxa : x < spacing/2) :
    periodDensity (periodCoordinate x)*periodSlope x = 6*sqrt halfValue := by
  have ha : x < spacing := by linarith [spacing_pos]
  let y := realP x
  let v := halfValue/y
  have hy : 0 < y := realP_pos hx ha
  have hv : 0 < v := div_pos halfValue_pos hy
  have hvy : v*y = halfValue := div_mul_cancel₀ _ hy.ne'
  have hj : (realP' x)^2 = 4*y^3*(1-v^3) := by
    calc
      _ = 4*y^3-4*halfValue^3 := realP'_sq hx ha
      _ = _ := by rw [← hvy,mul_pow]; ring
  have hv₁ : v^3 < 1 := by
    have hp := sq_pos_of_neg (realP'_negative hx hxa)
    rw [hj] at hp
    exact sub_pos.mp ((mul_pos_iff_of_pos_left (by positivity : 0 < 4*y^3)).mp hp)
  have hder : periodSlope x^2 = 36*halfValue*(v^5*(1-v^3)) := by
    change (-3*v^3*realP' x/y)^2 = _
    rw [div_pow,mul_pow,hj]
    field_simp [hy.ne']
    rw [← hvy]
    ring
  have h : (periodDensity (periodCoordinate x)*periodSlope x)^2 = (6*sqrt halfValue)^2 := by
    rw [mul_pow,hder,show periodCoordinate x = v^3 by rfl,density_sq hv hv₁,
      mul_pow,Real.sq_sqrt halfValue_pos.le]
    field_simp [(pow_pos hv 5).ne',(sub_pos.mpr hv₁).ne']
    <;> ring
  have hp : 0 < periodDensity (periodCoordinate x)*periodSlope x := mul_pos
    (mul_pos (rpow_pos_of_pos (pow_pos hv _) _) (rpow_pos_of_pos (sub_pos.mpr hv₁) _))
    (slope_pos hx hxa)
  nlinarith only [h,hp,Real.sqrt_nonneg halfValue]

/-- Integration from the double pole to the real half-period. -/
theorem half_period_integral : periodBeta = 3*spacing*sqrt halfValue := by
  have ha : 0 < spacing/2 := by linarith [spacing_pos]
  have hc : ContinuousOn periodCoordinate (Set.uIcc 0 (spacing/2)) := by
    rw [Set.uIcc_of_le ha.le]
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hp
    · exact coordinate_continuous_zero.continuousWithinAt
    · exact (coordinate_deriv hp (by linarith [hx.2,spacing_pos])).continuousAt.continuousWithinAt
  have h := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g:=periodDensity) hc
    (fun x hx => by
      rw [min_eq_left ha.le,max_eq_right ha.le] at hx
      exact coordinate_deriv hx.1 (by linarith [hx.2,spacing_pos]))
    (fun x hx => by
      rw [min_eq_left ha.le,max_eq_right ha.le] at hx
      exact (slope_pos hx.1 hx.2).le)
  rw [coordinate_zero,coordinate_half] at h
  rw [periodBeta,← h]
  simp only [Function.comp_apply]
  rw [intervalIntegral.integral_congr_Ioo_of_le ha.le
    (g:=fun _ => 6*sqrt halfValue) (fun _ hx => period_substitution hx.1 hx.2),
    intervalIntegral.integral_const]
  simp [smul_eq_mul]
  <;> ring

private theorem power_twenty_four (x r : ℝ) (hx : 0 < x) :
    (x^r)^24 = x^(r*24) := by rw [← rpow_natCast _ 24,← rpow_mul hx.le]; norm_num

/-- The eta value of the equilateral lattice, obtained from its real half-period. -/
theorem hexagonal_eta_from_period : hexagonalEtaValue := by
  let Z := Gamma (1/3)
  let t := spacing*sqrt halfValue
  have hZ : 0 < Z := Gamma_pos_of_pos (by norm_num)
  have hg : periods.g₃ = ((4*halfValue^3:ℝ):ℂ) := by
    rw [← halfPeriod_cube]
    push_cast
    change 4*periods.weierstrassP ((spacing:ℂ)/2)^3 = 4*((realP (spacing/2):ℝ):ℂ)^3
    rw [realP_coe,Complex.ofReal_div,Complex.ofReal_ofNat]
  have he := congrArg norm eta_discriminant
  rw [hg] at he
  norm_num only [norm_mul,norm_pow,norm_neg,Complex.norm_ofNat,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos spacing_pos,abs_of_pos Real.pi_pos,
    abs_of_pos (by positivity [halfValue_pos] : 0 < 4*halfValue^3)] at he
  have ht : 2^(1/3:ℝ)*t = Z^3/(2*π) := by
    have h := periodBeta_normalized
    rw [half_period_integral] at h
    dsimp only [t,Z]
    linarith only [h]
  have h₁ : (2^(1/3:ℝ))^12 = (16:ℝ) := by
    rw [← rpow_natCast _ 12,← rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have h₂ : 16*t^12 = (Z^3/(2*π))^12 := calc
    _ = (2^(1/3:ℝ)*t)^12 := by rw [mul_pow (2^(1/3:ℝ)) t,h₁]
    _ = _ := by rw [ht]
  have h₃ : spacing^6*(4*halfValue^3) = 4*t^6 := by
    dsimp only [t]
    rw [mul_pow,show (sqrt halfValue)^6 = ((sqrt halfValue)^2)^3 by ring,Real.sq_sqrt halfValue_pos.le]
    ring
  rw [abs_of_pos halfValue_pos,h₃] at he
  have h₄ : (2*π)^12 * ‖ModularForm.eta tau‖^24 = 27*(Z^3/(2*π))^12 := by
    rw [← h₂]
    linear_combination he
  unfold hexagonalEtaValue
  apply (pow_left_inj₀ (norm_nonneg _) (by positivity [hZ]) (by decide : 24 ≠ 0)).mp
  rw [div_pow,mul_pow,power_twenty_four _ _ (by norm_num : (0:ℝ)<3),
    power_twenty_four _ _ hZ]
  norm_num [show (1/8:ℝ)*24 = 3 by norm_num,show (3/2:ℝ)*24 = 36 by norm_num]
  rw [eq_div_iff (pow_ne_zero _ (by positivity))]
  have hπ : (2*π:ℝ) ≠ 0 := by positivity
  rw [div_pow] at h₄
  field_simp [hπ] at h₄
  linear_combination h₄

/-- The pole constant of the normalized triangular theta potential. -/
theorem etaConstant_eq_latticeConstant : etaConstant = latticeConstant :=
  etaConstant_eq_of_hexagonalEtaValue hexagonal_eta_from_period

/-- Rescaling the area-one lattice to the unit sphere gives the stated BHS constant. -/
theorem etaConstant_shift : etaConstant + log (4*π)/2 = bhs :=
  bhs_of_hexagonalEtaValue hexagonal_eta_from_period

end SphericalLogEnergy.Triangular
