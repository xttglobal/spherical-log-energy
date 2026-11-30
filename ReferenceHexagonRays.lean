/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReferenceStationarityPolar
import ClippedCircleCompatibility
import ReferenceSector
import SectorActionNormalization
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

noncomputable section
namespace SphericalLogEnergy.Sector.ReferenceGreen
open Set MeasureTheory Real Triangular Filter Stationarity
open scoped Topology

theorem regular_on_ray {r θ : ℝ} (hr : |r|≤clipRadius) (ht : θ∈Icc (-(π/6)) (π/6)) :
    trialRegular inradius 0 (π/6) r θ=coreShift+reField r θ := by
  have hl := (sectorLength_bounds hexagon_reference_admissible
    (show θ∈Icc (0-π/6) (0+π/6) by simpa using ht)).2
  have hp : 0 ≤ sectorLength inradius θ := (show 0 ≤ inradius by unfold inradius spacing; positivity).trans hl.1
  rw [trialRegular,reference_angular_harmonics hr,reference_angular_harmonics (by simpa only [abs_of_nonneg hp] using hl.2),reference_facet_trace ht]
  change _ = coreShift+(harmonicField (polarPoint r θ)).re
  ring

theorem physical_ray_dirichlet {θ : ℝ} (ht : θ∈Ioo (-(π/6)) (π/6)) :
    sectorDirichlet inradius 0 (π/6) θ =
      ∫ r in (0:ℝ)..sectorLength inradius θ,r*((polarSlope r θ).re^2+(polarSlope r θ).im^2) := by
  have hl := (sectorLength_bounds hexagon_reference_admissible
    (show θ∈Icc (0-π/6) (0+π/6) by simpa using mem_Icc_of_Ioo ht)).2
  have hp : 0 ≤ sectorLength inradius θ := (show 0 ≤ inradius by unfold inradius spacing; positivity).trans hl.1
  apply intervalIntegral.integral_congr_Ioo_of_le hp
  intro r hr
  have hsm : |r|<clipRadius := (abs_of_pos hr.1).symm ▸ hr.2.trans_le hl.2
  have sq := hsm.trans clip_below_spacing
  have hre : (fun s => trialRegular inradius 0 (π/6) s θ)=ᶠ[𝓝 r] (fun s => coreShift+reField s θ) := by
    filter_upwards [continuous_abs.continuousAt.eventually_lt (g:=fun _ => clipRadius) continuousAt_const hsm] with s hs
    exact regular_on_ray hs.le (mem_Icc_of_Ioo ht)
  have hae : (fun t => trialRegular inradius 0 (π/6) r t)=ᶠ[𝓝 θ] (fun t => coreShift+reField r t) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with t h
    exact regular_on_ray hsm.le (mem_Icc_of_Ioo h)
  have hd := ((polar_re_derivative (hasDerivAt_id r) (hasDerivAt_const r θ) sq).const_add coreShift).deriv
  have ha := ((polar_re_derivative (hasDerivAt_const θ r) (hasDerivAt_id θ) sq).const_add coreShift).deriv
  change ((deriv (fun s => trialRegular inradius 0 (π/6) s θ) r)^2+
     (deriv (fun t => trialRegular inradius 0 (π/6) r t) θ)^2/r^2)*r=_
  rw [hre.deriv_eq,hae.deriv_eq]
  change deriv (fun s => coreShift+reField s θ) r=_ at hd
  change deriv (fun t => coreShift+reField r t) θ=_ at ha
  rw [hd,ha]
  simp only [id_eq,mul_one,one_mul,zero_mul,mul_zero,sub_zero,zero_sub,even_two.neg_pow]
  field_simp [hr.1.ne'] <;> ring

def polePrimitive (r : ℝ) := -r*(r*log r)/2+r^2/4+π*r^4/8

theorem pole_density_continuous : Continuous (fun r => r*singularRadial r) := by
  have he (r : ℝ) : r*singularRadial r= -(r*log r)+(π/2)*r^3 := by unfold singularRadial; ring
  simp_rw [he]; exact continuous_mul_log.neg.add (continuous_const.mul (continuous_id.pow 3))

theorem pole_mass {L : ℝ} (hL : 0≤L) :
    (∫ r in (0:ℝ)..L,r*singularRadial r)=polePrimitive L := by
  have cp : Continuous polePrimitive := (((continuous_id.neg.mul continuous_mul_log).div_const 2).add
    ((continuous_id.pow 2).div_const 4)).add ((continuous_const.mul (continuous_id.pow 4)).div_const 8)
  have hd (r : ℝ) (hr : r∈Ioo 0 L) : HasDerivAt polePrimitive (r*singularRadial r) r := by
    apply (((((hasDerivAt_id r).neg.mul (hasDerivAt_mul_log hr.1.ne')).div_const 2).add
      ((hasDerivAt_pow 2 r).div_const 4)).add (((hasDerivAt_pow 4 r).const_mul π).div_const 8)).congr_deriv
    simp only [id_eq,Pi.neg_apply,singularRadial]; ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL cp.continuousOn hd (pole_density_continuous.intervalIntegrable ..)
  simpa [polePrimitive] using h

end SphericalLogEnergy.Sector.ReferenceGreen
