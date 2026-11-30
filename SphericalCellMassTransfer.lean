/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SphericalPhysicalRays

noncomputable section
open Filter Real MeasureTheory Set
open Finset (sum_congr)
open scoped Classical Topology
namespace SphericalLogEnergy
open Sector

/-- The exact Jacobian on a physical clipped ray, for arbitrary radial tests. -/
theorem clipped_ray_mass_change {ρ U : ℝ} (hρ : 0<ρ) (hU : U∈Set.Ioo (0:ℝ) 1) (θ : ℝ) (v : ℝ → ℝ) :
    (∫ s in (0:ℝ)..U, s*(chartAreaDensity (s • meridianUnit θ)*v (gnomonicRadius ρ s))) =
      ∫ r in (0:ℝ)..gnomonicRadius ρ U, r*v r/(ρ^2*(gnomonicFactor ρ r)^3) := by
  let g := fun r => r*v r/(ρ^2*(gnomonicFactor ρ r)^3)
  have he := gnomonic_radial_integral hρ le_rfl hU.1.le hU.2 g
  rw [show gnomonicRadius ρ 0=0 by simp [gnomonicRadius]] at he
  apply Eq.trans _ he
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le hU.1.le] at hs
  have h := (gnomonic_area_factors hρ (show s∈Ico 0 1 from ⟨hs.1,hs.2.trans_lt hU.2⟩)).2.2
  have hfac : chartAreaDensity (s • meridianUnit θ)=(2/(1+s^2))^2 := by
    unfold chartAreaDensity
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1,norm_meridianUnit,mul_one]
  dsimp only [g]
  rw [hfac,show s*((2/(1+s^2))^2*v (gnomonicRadius ρ s))=((2/(1+s^2))^2*s)*v (gnomonicRadius ρ s) by ring,h]
  ring

theorem clipped_mass_on_ray {N : ℕ} (hN : 0<N) {X : Configuration N}
    (hs : Separated X (2/sqrt N)) (i : Fin N) (f : Point → ℝ) (θ : ℝ) :
    let ρ := densityScale N
    let S := siteSet X i ρ
    let U := voronoiCell X i ∩ sphericalClip (X i) ρ clipRadius
    (∫ s in Ioi (0:ℝ), s*(chartAreaDensity (s • meridianUnit θ)*U.indicator f (polarChart (-(X i)) s θ))) =
      ∫ s in (0:ℝ)..chartExit ρ S θ, s*(chartAreaDensity (s • meridianUnit θ)*f (polarChart (-(X i)) s θ)) := by
  let S := siteSet X i (densityScale N)
  let ρ := densityScale N
  let U := voronoiCell X i ∩ sphericalClip (X i) ρ clipRadius
  have hρ : 0<ρ := by unfold ρ densityScale; positivity
  dsimp only
  let u := chartExit ρ S θ
  let F (s : ℝ) := s*(chartAreaDensity (s • meridianUnit θ)*f (polarChart (-(X i)) s θ))
  have hu := (chartExit_spec hρ S θ).1.1
  calc
    _ = ∫ s in Ioi (0:ℝ), (Iic u).indicator F s := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s hs₀
      dsimp only
      have he := clipped_cell_ray_iff hN hs i hs₀.le θ
      by_cases hs : s≤u
      · have hc : polarChart (-(X i)) s θ∈U := he.mpr hs
        rw [indicator_of_mem hc,indicator_of_mem (show s∈Iic u from hs)]
      · have hc : polarChart (-(X i)) s θ∉U := fun h => hs (he.mp h)
        rw [indicator_of_notMem hc,indicator_of_notMem (show s∉Iic u from hs),mul_zero,mul_zero]
    _ = _ := by
      change (∫ s in Ioi (0:ℝ), (Iic u).indicator F s)=∫ s in (0:ℝ)..u, F s
      rw [integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,inter_comm,Ioi_inter_Iic,intervalIntegral.integral_of_le (show 0<u from hu).le]

/-- Physical integral in one clipped Voronoi cell, with its true area weight
and its actual angle-dependent radial endpoint. -/
theorem cell_mass_radial {N : ℕ} (p : Point) (hN : 0<N) {X : Configuration N}
    (hs : Separated X (2/sqrt N)) (i : Fin N) {f : Point → ℝ} (hm : Measurable f) (hi : Integrable f (sphereArea p)) :
    let S := siteSet X i (densityScale N)
    let ρ := densityScale N
    let U := voronoiCell X i ∩ sphericalClip (X i) ρ clipRadius
    (∫ y in U, f y ∂sphereArea p) = ∫ θ in Ioo (-π) π,
      ∫ s in (0:ℝ)..chartExit ρ S θ, s*(chartAreaDensity (s • meridianUnit θ)*f (polarChart (-(X i)) s θ)) := by
  let ρ := densityScale N
  let U := voronoiCell X i ∩ sphericalClip (X i) ρ clipRadius
  have hmU : MeasurableSet U := (voronoiCell_closed ..).measurableSet.inter (sphericalClip_closed ..).measurableSet
  change (∫ y in U, f y ∂sphereArea p)=_
  rw [←integral_indicator hmU,sphere_polar_fubini p (-(X i)) (hm.indicator hmU) (hi.indicator hmU)]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro θ _
  exact clipped_mass_on_ray hN hs i f θ

theorem placed_mass_on_gnomonic_ray {N : ℕ} (hN : 0<N) {X : Configuration N}
    (hx : Function.Injective X) (hs : Separated X (2/sqrt N)) (i : Fin N) (θ : ℝ) :
    let ρ := densityScale N
    let S := siteSet X i ρ
    (N:ℝ)/(2*π)*(∫ s in (0:ℝ)..chartExit ρ S θ,
      s*(chartAreaDensity (s • meridianUnit θ)*placedTrial hN X (polarChart (-(X i)) s θ))) =
      ∫ r in (0:ℝ)..angularExit S θ, physicalMassDensity ρ r (angularField S θ r) := by
  let ρ := densityScale N
  let S := siteSet X i ρ
  let f := placedTrial hN X
  have hρ : 0<ρ := by unfold ρ densityScale; positivity
  have hρsq : ρ^2=N/(4*π) := sq_sqrt (by positivity)
  let U := chartExit ρ S θ
  obtain ⟨hU,hEU⟩ := chartExit_spec hρ S θ
  have he : (∫ s in (0:ℝ)..U, s*(chartAreaDensity (s • meridianUnit θ)*f (polarChart (-(X i)) s θ))) =
      ∫ s in (0:ℝ)..U, s*(chartAreaDensity (s • meridianUnit θ)*angularField S θ (gnomonicRadius ρ s)) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards with s hs'
    have hu' : s∈Ioc 0 U := by simpa [uIoc_of_le (show 0<U from hU.1).le] using hs'
    have hsmall := hu'.2.trans_lt hU.2
    have he := (gnomonicRadius_strictMono hρ).monotoneOn ⟨hu'.1.le,hsmall⟩ ⟨hU.1.le,hU.2⟩ hu'.2
    rw [hEU] at he
    rw [show f (polarChart (-(X i)) s θ) = angularField S θ (gnomonicRadius ρ s) from placed_on_ray hN hx hs i hu'.1 hsmall (norm_meridianUnit _) he]
  change (N:ℝ)/(2*π)*(∫ s in (0:ℝ)..U, s*(chartAreaDensity (s • meridianUnit θ)*f (polarChart (-(X i)) s θ))) = ∫ r in (0:ℝ)..angularExit S θ, physicalMassDensity ρ r (angularField S θ r)
  change gnomonicRadius ρ U=angularExit S θ at hEU
  rw [he,clipped_ray_mass_change hρ hU,hEU,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r _
  unfold physicalMassDensity
  rw [hρsq]
  field_simp
  ring

theorem placed_gnomonic_mass {N : ℕ} (p : Point) (hN : 0<N) {X : Configuration N} (hx : Function.Injective X)
    (hs : Separated X (2/sqrt N)) :
    (N:ℝ)/(2*π)*(∫ y, placedTrial hN X y ∂sphereArea p)=
      ∑ i, ∫ θ in Ioo (-π) π, ∫ r in (0:ℝ)..angularExit (siteSet X i (densityScale N)) θ,
        physicalMassDensity (densityScale N) r (angularField (siteSet X i (densityScale N)) θ r) := by
  let ρ := densityScale N
  let f := placedTrial hN X
  have hm := placedTrial_measurable hN hx hs
  have hi := placedTrial_integrable p hN hx hs
  rw [integral_spherical_cells p hN hx hi,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  let S := siteSet X i ρ
  let V := voronoiCell X i
  let C := sphericalClip (X i) ρ clipRadius
  have hred : (∫ y in V, f y ∂sphereArea p)=∫ y in V∩C, f y ∂sphereArea p := by
    rw [←setIntegral_indicator (s := V) (sphericalClip_closed (X i) ρ clipRadius).measurableSet]
    apply setIntegral_congr_fun (voronoiCell_closed ..).measurableSet
    intro y hy
    by_cases hc : y∈C
    · rw [indicator_of_mem hc]
    · rw [indicator_of_notMem hc]
      exact (placedTrial_zero_neighborhood hN X hy hc).self_of_nhds
  rw [hred,cell_mass_radial p hN hs i hm hi,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro θ _
  exact placed_mass_on_gnomonic_ray hN hx hs i θ

end SphericalLogEnergy
