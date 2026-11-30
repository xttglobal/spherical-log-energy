/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InteriorProfiles
import PhysicalQuadrature

noncomputable section
namespace SphericalLogEnergy.Sector
open Real Set Finset MeasureTheory

def complexActionError (d m w : ℂ) : ℂ :=
  w*(∫ x in (-1:ℝ)..1,raySeriesError d m w x)+
    (w*(∫ x in (-1:ℝ)..1,contourIntegrand d m w x)-
      w*(∑ i,(Gauss.weight i:ℂ)*contourIntegrand d m w (Gauss.node i)))

theorem complex_action_error_bound {d₀ m₀ w₀ : ℝ} {d m w : ℂ}
    (H : ComplexParameters d₀ m₀ w₀ d m w) : ‖complexActionError d m w‖≤19/10^14 := by
  have hw : ‖w‖≤1.12 := by
    have h := norm_sub_norm_le w (w₀:ℂ)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg H.admissible.width] at h
    linarith only [h,H.width,H.admissible.angle_bound,H.admissible.midpoint]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=(-1:ℝ)) (b:=1)
    (f:=raySeriesError d m w) (C:=81/10^15) (fun u hu => raySeriesError_bound H (by
      rw [Set.uIoc_of_le (by norm_num)] at hu; exact Ioc_subset_Icc_self hu))
  have hi : ‖∫ u in (-1:ℝ)..1,raySeriesError d m w u‖≤2*(81/10^15) := h.trans (by norm_num)
  unfold complexActionError
  apply (norm_add_le ..).trans
  rw [norm_mul]
  linarith only [mul_le_mul hw hi (norm_nonneg _) (by norm_num),complex_physical_quadrature H]

end SphericalLogEnergy.Sector
