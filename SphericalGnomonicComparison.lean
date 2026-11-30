/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SphericalCellMassTransfer
import SphericalCellDirichlet
import SphericalCutoffControl

noncomputable section
open Set Filter Real MeasureTheory
open scoped Topology InnerProductSpace
namespace SphericalLogEnergy
open Sector

def placedMassSum {N : ℕ} (X : Configuration N) :=
  ∑ i, ∫ θ in Ioo (-π) π, ∫ r in (0:ℝ)..angularExit (siteSet X i (densityScale N)) θ,
    physicalMassDensity (densityScale N) r (angularField (siteSet X i (densityScale N)) θ r)

def gnomonicDirichletSum {N : ℕ} (X : Configuration N) (δ : ℝ) :=
  ∑ i, ∫ θ in Ioo (-π) π, ∫ r in δ..angularExit (siteSet X i (densityScale N)) θ,
    gnomonicRayDirichlet (densityScale N) (siteSet X i (densityScale N)) θ r

theorem excised_gnomonic_integral {N : ℕ} (p : Point) (hN : 0<N) {X : Configuration N}
    (hx : Function.Injective X) (hs : Separated X (2/sqrt N)) {G : Point → Space} (hm : Measurable G)
    (hb : ∃ M : ℝ, ∀ y, ‖G y‖≤M) (ht : ∀ y, ⟪trialGradient X G y,(y:Space)⟫_ℝ=0)
    (hg : ∀ᵐ y ∂sphereArea p, IsCurveGradientAt (placedTrial hN X) (trialGradient X G) y) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), geodesicExcisedEnergy p X G ε =
      gnomonicDirichletSum X (densityScale N*tan ε)-(N:ℝ)*log ε⁻¹ := by
  filter_upwards [eventually_all_radial_cuts hN hs,self_mem_nhdsWithin (s := Ioi (0:ℝ))] with ε hc hε
  obtain ⟨he,hδ,hR⟩ := hc
  have hi := trialGradient_integrableOn p X hm hb (ε := ε) ⟨hε,he.2.le⟩
  rw [geodesicExcisedEnergy,integral_spherical_cell_excision p hN hx ⟨he.1,he.2.le⟩ hi,Finset.sum_div,gnomonicDirichletSum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  let U := cellCut X i ε
  have hU : MeasurableSet U := (voronoiCell_closed ..).measurableSet.inter (isClosed_le continuous_const (continuous_id.dist continuous_const)).measurableSet
  have hsub : U ⊆ geodesicExterior X ε := fun y hy => (geodesicExterior_on_cell X hy.1 ⟨he.1,he.2.le⟩).mpr hy.2
  change (∫ y in U, ‖trialGradient X G y‖^2 ∂sphereArea p)/(2*π)=_
  rw [polar_dirichlet_fubini p (-(X i)) hU (trialGradient_measurable X hm) hg ht (hi.mono hsub le_rfl),←integral_div]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro θ _
  exact ray_dirichlet_transfer hN hx hs i θ ε he hδ.le (hR i θ)

/-- Complete lower comparison for the actual trial using only its physical
radial integrals in lattice units. The singular subtraction appears once per
site and contains the physical geodesic radius. -/
theorem placed_gnomonic_comparison {N : ℕ} (p : Point) (hN : 0<N) {X : Configuration N}
    (hx : Function.Injective X) (hs : Separated X (2/sqrt N)) :
    ∃ D : ℝ, Tendsto (fun ε => gnomonicDirichletSum X (densityScale N*tan ε)-(N:ℝ)*log ε⁻¹) (𝓝[>] 0) (𝓝 D) ∧
      2*N*(coreShift-log (densityScale N))-placedMassSum X-D≤orderedEnergy X-background*(N:ℝ)^2 := by
  obtain ⟨G,D,hm,hb,ht,hg,hl,_,hlo⟩ := placed_trial_comparison p hN hx hs
  rw [placed_gnomonic_mass p hN hx hs] at hlo
  exact ⟨D,hl.congr' (excised_gnomonic_integral p hN hx hs hm hb ht hg),hlo⟩

end SphericalLogEnergy
