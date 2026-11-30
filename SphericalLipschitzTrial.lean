/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SphericalLipschitzGradient
import SphericalGeodesicTrial

noncomputable section
open MeasureTheory Set Filter Finset Real
open scoped Topology NNReal InnerProductSpace
namespace SphericalLogEnergy

/-- Every Lipschitz regular correction gives a true finite-part comparison,
using the geodesic caps and the physical tangential gradient of the trial. -/
theorem lipschitz_spherical_trial {N : ℕ} (p : Point) {X : Configuration N} (hi : Function.Injective X)
    {f : Point → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) :
    ∃ (G : Point → Space) (D : ℝ), Measurable G ∧ (∃ B : ℝ, ∀ y, ‖G y‖ ≤ B) ∧
      (∀ y, ⟪G y,(y:Space)⟫_ℝ = 0) ∧ HasMeridianGradient f G ∧
      Tendsto (geodesicExcisedEnergy p X G) (𝓝[>] 0) (𝓝 D) ∧
      orderedEnergy X - background*(N:ℝ)^2 =
        2*(∑ i, trialPoleValue X f i) - (N:ℝ)/(2*π)*(∫ y, trialPotential X f y ∂sphereArea p)
          - D + dirichletIntegral p G ∧
      2*(∑ i, trialPoleValue X f i) - (N:ℝ)/(2*π)*(∫ y, trialPotential X f y ∂sphereArea p)
        - D ≤ orderedEnergy X - background*(N:ℝ)^2 := by
  obtain ⟨G,hm,hB,ht,hG⟩ := exists_bounded_spherical_gradient p hf
  obtain ⟨D,hd,he,hl⟩ := spherical_trial_comparison p hi hf hm hB hG
  exact ⟨G,D,hm,hB,ht,hG,geodesic_renormalization p X G hd,he,hl⟩

end SphericalLogEnergy
