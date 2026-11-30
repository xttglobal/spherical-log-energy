/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SectorCircularAction

noncomputable section
open Set Real Filter MeasureTheory
open scoped Topology
namespace SphericalLogEnergy.Sector

/-- A continuous majorant for the inner boundary error, uniform over a
family whose regular parts approach their common value at linear speed. -/
def innerError (c K r : ℝ) :=
  |π*r^4/8-r^2/2+r*(r*log r)-(π*r^2/2+c)*(r^2-1/π)-c/π|+
  |1/π-r^2| * (K*r)

theorem innerError_tendsTo_zero (c K : ℝ) :
    Tendsto (innerError c K) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous (innerError c K) := by
    unfold innerError
    fun_prop (disch := exact continuous_mul_log)
  have hzero : innerError c K 0=0 := by simp [innerError,div_eq_mul_inv]
  simpa only [hzero] using (hc.continuousAt (x := (0:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))

theorem rayBoundary_error {V : ℝ → ℝ} {K r : ℝ}
    (he : |V r-V 0|≤K*r) :
    rayBoundary V r+log r/(2*π)-V 0/π ≤ innerError (V 0) K r := by
  let base := π*r^4/8-r^2/2+r*(r*log r)-(π*r^2/2+V 0)*(r^2-1/π)-V 0/π
  have heq : rayBoundary V r+log r/(2*π)-V 0/π =
      base+(1/π-r^2)*(V r-V 0) := by
    unfold base rayBoundary singularRadial
    field_simp [Real.pi_ne_zero]
    ring
  rw [heq]
  apply add_le_add (le_abs_self base)
  exact (le_abs_self _).trans ((abs_mul ..).le.trans (mul_le_mul_of_nonneg_left he (abs_nonneg _)))

/-- Removing the regular energy within the inner circle gives a one-sided
estimate at a finite cutoff. The error does not involve the angular derivative. -/
theorem flat_ray_lower_at_cut {V A B : ℝ → ℝ} {δ L K M : ℝ}
    (hδ : 0<δ) (hle : δ≤L) (hV : HasLipschitzBoundOn V (Icc 0 L))
    (hm : Measurable B) (he : EqOn A B (Ioo 0 L))
    (hK : 0≤K) (hbound : ∀ r ∈ Ioo 0 L, ‖B r‖≤r*K)
    (hδV : |V δ-V 0|≤M*δ) :
    rayBoundary V L-(∫ r in (0:ℝ)..L, regularRayDensity V A r)/(2*π)-innerError (V 0) M δ ≤
      (∫ r in δ..L, flatRayDensity V A r)+log δ⁻¹/(2*π)+V 0/π := by
  have hsub : Icc δ L ⊆ Icc 0 L := Icc_subset_Icc_left hδ.le
  have hsub' : Ioo δ L ⊆ Ioo 0 L := Ioo_subset_Ioo_left hδ.le
  have hi := regular_ray_integrable le_rfl (hδ.le.trans hle) hV hm he hK hbound
  have hreg := (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mpr (hi.mono hsub le_rfl)
  have hreg₀ := (intervalIntegrable_iff_integrableOn_Icc_of_le hδ.le).mpr (hi.mono (Icc_subset_Icc_right hle) le_rfl)
  have hflat := flat_ray_integrable hδ hle (hV.mono hsub) hm (he.mono hsub') hK (fun r h => hbound r (hsub' h))
  have ham := annular_ray_action (A := A) hδ hle (hV.mono hsub)
  rw [intervalIntegral.integral_add hflat (hreg.div_const _),intervalIntegral.integral_div] at ham
  have hn : 0 ≤ ∫ r in (0:ℝ)..δ, regularRayDensity V A r :=
    intervalIntegral.integral_nonneg hδ.le (fun r hr => mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) hr.1)
  have hsum := intervalIntegral.integral_add_adjacent_intervals hreg₀ hreg
  have hpos := div_nonneg hn (show 0≤2*π by positivity)
  have herr := rayBoundary_error hδV
  rw [Real.log_inv,neg_div]
  rw [←hsum,add_div]
  linarith

end SphericalLogEnergy.Sector
