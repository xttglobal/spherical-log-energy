/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SphericalCellMassTransfer
import SphericalCutoffControl

noncomputable section
open Set Filter Real MeasureTheory
open scoped Topology
namespace SphericalLogEnergy
open Sector

def flatCellArea (S : Finset ℂ) := ∫ θ in Ioo (-π) π, (angularExit S θ)^2/2

private def radialAreaDensity (ρ r : ℝ) := r/(ρ^2*(gnomonicFactor ρ r)^3)

private theorem radialAreaDensity_continuous {ρ : ℝ} (hρ : 0<ρ) : Continuous (radialAreaDensity ρ) := by
  unfold radialAreaDensity gnomonicFactor
  apply continuous_id.div (by fun_prop)
  intro r
  exact (mul_pos (sq_pos_of_pos hρ) (pow_pos (Real.sqrt_pos.mpr (by positivity)) 3)).ne'

private theorem physical_area_integral {N : ℕ} (p : Point) (hN : 0<N) {X : Configuration N}
    (hs : Separated X (2/sqrt N)) (i : Fin N) :
    let S := siteSet X i (densityScale N)
    let ρ := densityScale N
    (∫ y in voronoiCell X i ∩ sphericalClip (X i) ρ clipRadius, (1:ℝ) ∂sphereArea p)=
      ∫ θ in Ioo (-π) π, ∫ r in (0:ℝ)..angularExit S θ, radialAreaDensity ρ r := by
  let ρ := densityScale N
  let S := siteSet X i ρ
  have hρ : 0<ρ := by unfold ρ densityScale; positivity
  dsimp only
  rw [cell_mass_radial p hN hs i measurable_const (integrable_const (1:ℝ))]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro θ _
  obtain ⟨hU,he⟩ := chartExit_spec hρ S θ
  simpa only [mul_one,he,radialAreaDensity] using clipped_ray_mass_change hρ hU θ (fun _ => (1:ℝ))

private theorem raw_area_bound {ρ L : ℝ} (hρ : 0<ρ) (hL : L∈Icc (0:ℝ) clipRadius) :
    L^2/2 ≤ ρ^2*(gnomonicFactor ρ clipRadius)^3*(∫ r in (0:ℝ)..L, radialAreaDensity ρ r) := by
  have hh : (∫ r in (0:ℝ)..L, r)=L^2/2 := by simp [integral_id]
  rw [←hh,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hL.1 (continuous_id.intervalIntegrable ..)
    ((continuous_const.mul (radialAreaDensity_continuous hρ)).intervalIntegrable ..)
  intro r hr
  have hg : gnomonicFactor ρ r≤gnomonicFactor ρ clipRadius := by
    apply sqrt_le_sqrt
    apply add_le_add_right
    apply div_le_div_of_nonneg_right _ (sq_nonneg ρ)
    exact (sq_le_sq₀ hr.1 (hr.1.trans (hr.2.trans hL.2))).mpr (hr.2.trans hL.2)
  have hp : 0<gnomonicFactor ρ r := by unfold gnomonicFactor; positivity
  change r ≤ (ρ^2*gnomonicFactor ρ clipRadius^3)*(r/(ρ^2*gnomonicFactor ρ r^3))
  rw [←mul_div_assoc,le_div_iff₀ (mul_pos (sq_pos_of_pos hρ) (pow_pos hp 3)),mul_comm (ρ^2*_) r]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hg 3) (sq_nonneg ρ)) hr.1

/-- The sum of the clipped flat areas has an explicit N-independent excess.
All cells are measured on the original spherical configuration. -/
theorem physical_flat_area_bound {N : ℕ} (p : Point) (hN : 3≤N) {X : Configuration N}
    (hx : Function.Injective X) (hs : Separated X (2/sqrt N)) :
    (∑ i, flatCellArea (siteSet X i (densityScale N)))≤N+11.73 := by
  let ρ := densityScale N
  let H := ρ^2*(gnomonicFactor ρ clipRadius)^3
  have hN₀ : 0<N := by omega
  have hρ : 0<ρ := by unfold ρ densityScale; positivity
  have hH : 0≤H := by unfold H gnomonicFactor; positivity
  have hr := radialAreaDensity_continuous hρ
  have h₁ (i : Fin N) : flatCellArea (siteSet X i ρ) ≤ H*(∫ y in voronoiCell X i, (1:ℝ) ∂sphereArea p) := by
    let S := siteSet X i ρ
    let U := voronoiCell X i ∩ sphericalClip (X i) ρ clipRadius
    have hu : (∫ y in U, (1:ℝ) ∂sphereArea p)≤∫ y in voronoiCell X i, (1:ℝ) ∂sphereArea p :=
      setIntegral_mono_set (integrable_const (1:ℝ)).integrableOn (.of_forall fun _ => zero_le_one) (ae_of_all _ fun x hx => hx.1)
    apply le_trans _ (mul_le_mul_of_nonneg_left hu hH)
    rw [physical_area_integral p hN₀ hs i,←integral_const_mul]
    have hl := angularExit_continuous S
    have hlhs : Continuous (fun θ => (angularExit S θ)^2/2) := (hl.pow 2).div_const 2
    have hrhs : Continuous (fun θ => H * (∫ r in (0:ℝ)..angularExit S θ, radialAreaDensity ρ r)) := continuous_const.mul ((intervalIntegral.continuous_primitive (fun a b => hr.intervalIntegrable (μ := volume) a b) 0).comp hl)
    apply setIntegral_mono_on (hlhs.continuousOn.integrableOn_compact isCompact_Icc |>.mono Ioo_subset_Icc_self le_rfl)
      (hrhs.continuousOn.integrableOn_compact isCompact_Icc |>.mono Ioo_subset_Icc_self le_rfl) measurableSet_Ioo
    intro θ _
    exact raw_area_bound hρ ⟨(angularExit_pos S θ).le,(angularExit_bounds hN₀ hs i θ).2⟩
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h₁ i)
  rw [←Finset.mul_sum,←integral_spherical_cells p hN₀ hx (integrable_const (1:ℝ)),integral_const,MeasureTheory.measureReal_def] at hsum
  have ht := sphereArea_total p
  rw [MeasureTheory.measureReal_def] at ht
  simp only [ht,smul_eq_mul,mul_one] at hsum
  apply hsum.trans
  apply le_trans _ (chart_area_excess hN)
  have hρsq : ρ^2=(N:ℝ)/(4*π) := sq_sqrt (by positivity)
  have hx' : 0≤1+4*π*radiusSq/(N:ℝ) := by unfold radiusSq; positivity
  have he : 1+clipRadius^2/ρ^2=1+4*π*radiusSq/N := by rw [clipRadius_sq,hρsq]; field_simp <;> ring
  apply le_of_eq
  change (ρ^2*(sqrt (1+clipRadius^2/ρ^2))^3)*(4*π)=_
  rw [he,Real.sqrt_eq_rpow,←Real.rpow_mul_natCast hx',hρsq]
  norm_num1
  field_simp [Real.pi_ne_zero] <;> ring

end SphericalLogEnergy
