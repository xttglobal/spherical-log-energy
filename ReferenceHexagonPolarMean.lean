/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReferenceHexagonMean
import ReferenceHexagonPolarIntegral
import ClippedCircleCompatibility

noncomputable section
namespace SphericalLogEnergy.Sector
open Set MeasureTheory Real Triangular

private def hexPatch := referenceHexagon.indicator patchedPotential
private def rayMean (θ : ℝ) := ∫ r in Ioi (0:ℝ), r*hexPatch (polarPoint r θ)

private theorem hexPatch_ae : hexPatch =ᵐ[volume] referenceHexagon.indicator thetaPotential := by
  have h : ∀ᵐ z : ℂ, z∉Triangular.lattice := compl_mem_ae_iff.mpr (lattice_countable.measure_zero _)
  filter_upwards [h] with z hz
  by_cases hs : z∈referenceHexagon <;> simp [hexPatch,hs,patchedPotential,hz]

private theorem rayMean_periodic : Function.Periodic rayMean (π/3) := by
  have rrot (z : ℂ) : hexPatch (tau*z)=hexPatch z := by
    by_cases hs : z∈referenceHexagon
    · rw [hexPatch,indicator_of_mem ((referenceHexagon_rotate z).mpr hs),indicator_of_mem hs]
      by_cases hz : z∈Triangular.lattice
      · simp [patchedPotential,hz,(rotate_lattice _).mpr hz]
      · simp [patchedPotential,hz,(rotate_lattice _).not.mpr hz,thetaPotential_rotate hz]
    · simp [hexPatch,hs,(referenceHexagon_rotate z).not.mpr hs]
  intro θ
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r _
  have he : polarPoint r (θ+π/3)=tau*polarPoint r θ := by
    rw [polarPoint,Complex.ofReal_add,add_mul,Complex.exp_add,tau_eq,polarPoint]; ring
  change r*hexPatch (polarPoint r (θ+π/3))=r*hexPatch (polarPoint r θ)
  rw [he,rrot]

private theorem rayMean_sector {θ : ℝ} (ht : θ∈Icc (-(π/6)) (π/6)) :
    rayMean θ=∫ r in (0:ℝ)..sectorLength inradius θ, r*thetaPotential (polarPoint r θ) := by
  let L := sectorLength inradius θ
  have hL := (sectorLength_bounds hexagon_reference_admissible (show θ∈Icc (0-π/6) (0+π/6) by simpa using ht)).2
  have hpos : 0≤L := (show 0 ≤ inradius by unfold inradius spacing; positivity).trans hL.1
  let F (r : ℝ) := r*thetaPotential (polarPoint r θ)
  change (∫ r in Ioi (0:ℝ), r*hexPatch (polarPoint r θ))=∫ r in (0:ℝ)..L,F r
  calc
    _ = ∫ r in Ioi (0:ℝ), (Iic L).indicator F r := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      have hr' : 0<r := hr
      change r*hexPatch (polarPoint r θ)=(Iic L).indicator F r
      by_cases hl : r≤L
      · have hn : ‖polarPoint r θ‖=r := (polarPoint_norm ..).trans (abs_of_pos hr')
        have nz : polarPoint r θ ≠ 0 := norm_pos_iff.mp (hn.symm ▸ hr')
        have hnl : polarPoint r θ∉Triangular.lattice := fun h => by
          have hh := spacing_le_norm_of_lattice h nz
          rw [hn] at hh
          exact (not_le.mpr (hl.trans_lt (hL.2.trans_lt clip_below_spacing))) hh
        rw [hexPatch,indicator_of_mem ((referenceHexagon_on_sector hr'.le ht).mpr hl),
          patchedPotential,if_neg hnl,indicator_of_mem (show r∈Iic L from hl)]
      · rw [hexPatch,indicator_of_notMem ((referenceHexagon_on_sector hr'.le ht).not.mpr hl),
          indicator_of_notMem (show r∉Iic L from hl),mul_zero]
    _ = _ := by
      rw [integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,inter_comm,
        Ioi_inter_Iic,intervalIntegral.integral_of_le hpos]

/-- Six congruent sectors cover the fundamental physical hexagon, with the
radial Jacobian and the actual lattice Green function on each ray. -/
theorem reference_sector_green_mean :
    (∫ θ in (-(π/6))..(π/6), ∫ r in (0:ℝ)..sectorLength inradius θ,
      r*thetaPotential (polarPoint r θ))=0 := by
  have hm : Measurable thetaPotential := by
    exact (thetaRatio_differentiable.continuous.measurable.norm.log.neg).add (by fun_prop : Measurable (fun z : ℂ => π*(z.im/spacing)^2/tau.im))
  have hp : Measurable hexPatch := by
    exact (measurable_const.ite lattice_countable.measurableSet hm).indicator referenceHexagon_closed.measurableSet
  have hi : Integrable hexPatch := ((integrable_indicator_iff referenceHexagon_closed.measurableSet).mpr
    (thetaPotential_locallyIntegrable.integrableOn_isCompact referenceHexagon_compact)).congr hexPatch_ae.symm
  obtain ⟨he,hg⟩ := reference_polar_fubini hp hi
  change (∫ z,hexPatch z)=(∫ θ in Ioo (-π) π,rayMean θ) at he
  change IntegrableOn rayMean (Ioo (-π) π) at hg
  rw [integral_congr_ae hexPatch_ae,integral_indicator referenceHexagon_closed.measurableSet,thetaPotential_hexagon_mean] at he
  have hr : IntervalIntegrable rayMean volume 0 (π/3) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mpr <| hg.mono_set (fun x hx => ⟨by linarith [hx.1,pi_pos],by linarith [hx.2,pi_pos]⟩)
  have h₆ := rayMean_periodic.intervalIntegral_add_zsmul_eq 6 (-π)
    (rayMean_periodic.intervalIntegrable₀ (by positivity) hr)
  norm_num only [Int.reduceNeg,Int.reduceAdd,zsmul_eq_mul,Int.cast_ofNat] at h₆
  rw [show -π+(6:ℝ)*(π/3)=π by ring] at h₆
  have hshift := rayMean_periodic.intervalIntegral_add_eq (-π) (-(π/6))
  rw [show -(π/6)+π/3=π/6 by ring] at hshift
  rw [hshift,intervalIntegral.integral_of_le (by linarith [pi_pos] : -π≤π),integral_Ioc_eq_integral_Ioo,←he] at h₆
  have hs : (∫ θ in (-(π/6))..(π/6),rayMean θ)=0 := by linarith
  refine Eq.trans ?_ hs
  apply intervalIntegral.integral_congr
  intro θ ht
  exact (rayMean_sector (by simpa only [uIcc_of_le (by linarith [pi_pos] : -(π/6)≤π/6)] using ht)).symm

end SphericalLogEnergy.Sector
