/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GnomonicMetric
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open Set Filter Real MeasureTheory Finset
namespace SphericalLogEnergy

def physicalDirichletDensity (ρ r vr vθ : ℝ) := (r*gnomonicFactor ρ r*vr^2+vθ^2/(r*gnomonicFactor ρ r))/(2*π)
def flatDirichletDensity (r vr vθ : ℝ) := (r*vr^2+vθ^2/r)/(2*π)
def physicalMassDensity (ρ r z : ℝ) := 2*r*z/(gnomonicFactor ρ r)^3

theorem physical_dirichlet_error {N : ℕ} (hN : 0<N) {r vr vθ : ℝ} (hr : 0<r)
    (hvr : |vr|≤21/r+800*r) (hvθ : |vθ|≤3+6300*r^2) :
    |physicalDirichletDensity (densityScale N) r vr vθ-flatDirichletDensity r vr vθ| ≤
      (900+80660000*r^4)*r/N := by
  let ρ := densityScale N
  let a := gnomonicFactor ρ r
  let x := r^2/ρ^2
  have hρ : 0<ρ := by unfold ρ densityScale; positivity
  have ha : 0<a := by unfold a gnomonicFactor; positivity
  have hx : 0≤x := by dsimp [x]; positivity
  obtain ⟨h₁,h₂,h₃,h₄,_,_⟩ := metric_factor_bounds hx
  change 0≤a-1 at h₁
  change a-1≤x/2 at h₂
  change 0≤1-a⁻¹ at h₃
  change 1-a⁻¹≤x/2 at h₄
  have hρeq : ρ^2=N/(4*π) := sq_sqrt (by positivity)
  have hfront : x/(4*π)=r^2/N := by dsimp [x]; rw [hρeq]; field_simp
  have hA : 0≤r*vr^2 := by positivity
  have hB : 0≤vθ^2/r := by positivity
  have alg : physicalDirichletDensity ρ r vr vθ-flatDirichletDensity r vr vθ =
      ((a-1)*(r*vr^2)-(1-a⁻¹)*(vθ^2/r))/(2*π) := by
    change (r*a*vr^2+vθ^2/(r*a))/(2*π)-(r*vr^2+vθ^2/r)/(2*π)=_
    field_simp [ha.ne',hr.ne',pi_ne_zero]; ring
  rw [show densityScale N=ρ from rfl,alg,abs_div,abs_of_pos (by positivity : 0<2*π)]
  apply le_trans (div_le_div_of_nonneg_right (abs_sub ..) (by positivity : 0≤2*π))
  rw [abs_of_nonneg (mul_nonneg h₁ hA),abs_of_nonneg (mul_nonneg h₃ hB)]
  calc
    _ ≤ ((x/2)*(r*vr^2)+(x/2)*(vθ^2/r))/(2*π) := by gcongr
    _ = ((vr^2+vθ^2/r^2)*r^2)*r/N := by
      have he : ((x/2)*(r*vr^2)+(x/2)*(vθ^2/r))/(2*π)=(r*vr^2+vθ^2/r)*(x/(4*π)) := by ring
      rw [he,hfront]; field_simp [hr.ne'] <;> ring
    _ ≤ _ := by gcongr; exact pointwise_gradient_transfer hr hvr hvθ

theorem physical_mass_error {N : ℕ} (hN : 0<N) {r z : ℝ} (hr : 0<r) (hz : |z|≤ -log r+36) :
    |physicalMassDensity (densityScale N) r z-2*r*z|≤(12*π/N)*((-log r+36)*r^3) := by
  let ρ := densityScale N
  let a := gnomonicFactor ρ r
  have hρ : 0<ρ := by unfold ρ densityScale; positivity
  obtain ⟨_,_,_,_,hlo,hhi⟩ := metric_factor_bounds (show 0≤r^2/ρ^2 by positivity)
  change 0≤1-a⁻¹^3 at hlo
  change 1-a⁻¹^3≤3*(r^2/ρ^2)/2 at hhi
  have hρeq : ρ^2=N/(4*π) := sq_sqrt (by positivity)
  have he : physicalMassDensity ρ r z-2*r*z= -(2*r*z*(1-a⁻¹^3)) := by
    change 2*r*z/a^3-2*r*z=_
    rw [div_eq_mul_inv,inv_pow]; ring
  rw [show densityScale N=ρ from rfl,he,abs_neg,abs_mul,abs_of_nonneg hlo,abs_mul,abs_of_pos (by positivity : 0<2*r)]
  calc
    _ ≤ 2*r*(-log r+36)*(3*(r^2/ρ^2)/2) := by
      have hzpos := (abs_nonneg z).trans hz
      gcongr <;> positivity
    _ = _ := by rw [hρeq]; field_simp; ring

end SphericalLogEnergy
