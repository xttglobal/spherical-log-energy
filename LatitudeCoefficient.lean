/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EquianharmonicPeriod

noncomputable section
namespace SphericalLogEnergy.Latitude
open Real Triangular

/-- Circumferential point count divided by √(Nx(1−x)) for an area-one triangular mesh. -/
def latitudeDensity := 2*sqrt π/spacing

theorem latitudeDensity_sq : latitudeDensity^2 = 2*π*sqrt 3 := by
  have ha : spacing^2 = 2/sqrt 3 := by rw [spacing,sq_sqrt (by positivity)]
  rw [latitudeDensity,div_pow,mul_pow,sq_sqrt pi_pos.le,ha]
  field_simp
  <;> ring

theorem staggered_nome : -exp (-(latitudeDensity^2)/2) = nome := by
  rw [latitudeDensity_sq,nome]
  congr 2
  ring

/-- Linear coefficient furnished by a staggered triangular mesh if the latitude sums converge
to their continuum limits. The equality of constants is exact. -/
theorem staggered_coefficient :
    log 2-log latitudeDensity+latitudeDensity^2/24-
      2*(∑' j : ℕ,log (1-nome^(j+1))) = bhs := by
  have ha : 0 < spacing := by unfold spacing; positivity
  rw [← etaConstant_shift,etaConstant,log_norm_eta,latitudeDensity_sq,latitudeDensity,
    log_div (by positivity) ha.ne',log_div (by positivity) ha.ne',
    log_mul (by norm_num) pi_pos.ne',log_mul (by norm_num) (sqrt_pos.mpr pi_pos).ne',
    log_sqrt pi_pos.le,log_mul (by norm_num) pi_pos.ne',
    show (4:ℝ) = 2^2 by norm_num,log_pow]
  ring

end SphericalLogEnergy.Latitude
