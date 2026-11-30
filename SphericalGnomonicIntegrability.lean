/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SphericalGnomonicComparison

noncomputable section
open Set Real MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace SphericalLogEnergy
open Sector

private theorem radial_fubini_integrable {F : ℝ × ℝ → ℝ} (h : IntegrableOn F polarDomain) :
    IntegrableOn (fun θ => ∫ r in Ioi (0:ℝ), F (r,θ)) (Ioo (-π) π) := by
  apply Integrable.integral_prod_right
  rwa [Measure.prod_restrict,←Measure.volume_eq_prod]

theorem gnomonic_mass_integrable {N : ℕ} (p : Point) (hN : 0<N) {X : Configuration N}
    (hx : Function.Injective X) (hs : Separated X (2/sqrt N)) (i : Fin N) :
    let S := siteSet X i (densityScale N)
    IntegrableOn (fun θ => ∫ r in (0:ℝ)..angularExit S θ,
      physicalMassDensity (densityScale N) r (angularField S θ r)) (Ioo (-π) π) := by
  let ρ := densityScale N
  let f := placedTrial hN X
  let U := voronoiCell X i ∩ sphericalClip (X i) ρ clipRadius
  have hU : MeasurableSet U := (voronoiCell_closed ..).measurableSet.inter (sphericalClip_closed ..).measurableSet
  have hF := sphere_polar_integrable p (-(X i)) ((placedTrial_measurable hN hx hs).indicator hU)
    ((placedTrial_integrable p hN hx hs).indicator hU)
  apply ((radial_fubini_integrable hF).const_mul ((N:ℝ)/(2*π))).congr
  filter_upwards with θ
  exact (congrArg (fun z : ℝ => (N:ℝ)/(2*π)*z) (clipped_mass_on_ray hN hs i f θ)).trans (placed_mass_on_gnomonic_ray hN hx hs i θ)

theorem eventually_gnomonic_dirichlet_integrable {N : ℕ} (p : Point) (hN : 0<N) {X : Configuration N}
    (hx : Function.Injective X) (hs : Separated X (2/sqrt N)) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i,
      let ρ := densityScale N
      let S := siteSet X i ρ
      IntegrableOn (fun θ => ∫ r in (ρ*tan ε)..angularExit S θ, gnomonicRayDirichlet ρ S θ r) (Ioo (-π) π) := by
  obtain ⟨G,_,hm,hb,ht,hg,_⟩ := placed_trial_comparison p hN hx hs
  filter_upwards [eventually_all_radial_cuts hN hs,self_mem_nhdsWithin (s := Ioi (0:ℝ))] with ε hc hp
  intro i
  obtain ⟨he,hδ,hc⟩ := hc
  have hI := trialGradient_integrableOn p X hm hb (ε := ε) ⟨hp,he.2.le⟩
  let U := cellCut X i ε
  have hU : MeasurableSet U := (voronoiCell_closed ..).measurableSet.inter (isClosed_le continuous_const (continuous_id.dist continuous_const)).measurableSet
  have hsub : U ⊆ geodesicExterior X ε := fun y hy => (geodesicExterior_on_cell X hy.1 ⟨he.1,he.2.le⟩).mpr hy.2
  have hF := polar_dirichlet_integrable p (-(X i)) hU (trialGradient_measurable X hm) hg ht (hI.mono hsub le_rfl)
  apply ((radial_fubini_integrable hF).div_const (2*π)).congr
  filter_upwards with θ
  exact ray_dirichlet_transfer hN hx hs i θ ε he hδ.le (hc i θ)

end SphericalLogEnergy
