/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GnomonicMetric
import VoronoiCells
import LatticeSector

noncomputable section
open Real Metric Set Filter
open scoped Topology
namespace SphericalLogEnergy

/-- The cosine of the angle at the origin, expressed in terms of chord distance. -/
def siteCosine (x y : Point) := 1 - dist y x ^ 2 / 2

/-- The gnomonic radius in lattice units. Used on the open hemisphere about x. -/
def siteRadius (ρ : ℝ) (x y : Point) := ρ*sqrt (1-siteCosine x y^2)/siteCosine x y

theorem siteCosine_chart (x : Point) (z : ℂ) :
    siteCosine x (chartPoint (-x) z) = (1-‖z‖^2)/(1+‖z‖^2) := by
  have h0 : chartPoint (-x) 0 = x := by simp [chartPoint_zero]
  unfold siteCosine
  rw [show dist (chartPoint (-x) z) x ^ 2 = _ from by simpa only [h0] using chord_dist_sq (-x) z 0]
  simp only [sub_zero,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero,mul_one]
  field_simp
  <;> ring

theorem siteRadius_chart (x : Point) (ρ : ℝ) (z : ℂ) :
    siteRadius ρ x (chartPoint (-x) z) = gnomonicRadius ρ ‖z‖ := by
  rw [siteRadius,siteCosine_chart]
  have hd : 0 < 1+‖z‖^2 := by positivity
  have hs : sqrt (1-((1-‖z‖^2)/(1+‖z‖^2))^2) = 2*‖z‖/(1+‖z‖^2) := by
    have e : 1-((1-‖z‖^2)/(1+‖z‖^2))^2 = (2*‖z‖/(1+‖z‖^2))^2 := by field_simp <;> ring
    rw [e,Real.sqrt_sq (by positivity)]
  rw [hs,gnomonicRadius,div_div_eq_mul_div]
  by_cases hn : 1-‖z‖^2 = 0
  · simp [hn]
  · field_simp
    <;> ring

theorem siteRadius_agrees {N : ℕ} (X : Configuration N) {i j : Fin N} {y : Point}
    (hi : y ∈ voronoiCell X i) (hj : y ∈ voronoiCell X j) :
    siteRadius ρ (X i) y = siteRadius ρ (X j) y := by
  simp only [siteRadius,siteCosine,le_antisymm (hi j) (hj i)]

/-- A chart-free spherical clipping test, including its outer boundary. -/
def sphericalClip (x : Point) (ρ R : ℝ) := {y : Point | 1/gnomonicFactor ρ R ≤ siteCosine x y}

theorem sphericalClip_closed (x : Point) (ρ R : ℝ) : IsClosed (sphericalClip x ρ R) :=
  isClosed_le continuous_const (by unfold siteCosine; fun_prop)

theorem sphericalClip_chart (x : Point) {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 ≤ R) {z : ℂ} (hz : ‖z‖ < 1) :
    chartPoint (-x) z ∈ sphericalClip x ρ R ↔ ‖gnomonic ρ z‖ ≤ R := by
  have hcos : 0 < (1-‖z‖^2)/(1+‖z‖^2) := by
    apply div_pos _ (by positivity)
    nlinarith [mul_pos (sub_pos.mpr hz) (by positivity : 0<1+‖z‖)]
  have hgf : 0 < gnomonicFactor ρ R := by unfold gnomonicFactor; positivity
  have hr : 0 ≤ gnomonicRadius ρ ‖z‖ := by rw [← gnomonic_norm hρ hz]; exact norm_nonneg _
  change 1/gnomonicFactor ρ R ≤ siteCosine x (chartPoint (-x) z) ↔ _
  rw [siteCosine_chart,gnomonic_norm hρ hz,div_le_iff₀ hgf,← div_le_iff₀' hcos]
  rw [show 1/((1-‖z‖^2)/(1+‖z‖^2)) = gnomonicFactor ρ (gnomonicRadius ρ ‖z‖) by
    rw [gnomonicFactor_eq hρ ⟨norm_nonneg _,hz⟩,one_div,inv_div]]
  unfold gnomonicFactor
  rw [Real.sqrt_le_sqrt_iff (by positivity),add_le_add_iff_left,div_le_div_iff_of_pos_right (by positivity)]
  exact sq_le_sq₀ hr hR

theorem clipped_spherical_cell_chart {N : ℕ} (X : Configuration N) (i : Fin N)
    {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 ≤ R) {z : ℂ} (hz : ‖z‖ < 1) :
    chartPoint (-(X i)) z ∈ sphericalClip (X i) ρ R ∩ voronoiCell X i ↔
      gnomonic ρ z ∈ clippedPlanarCell (effectiveSites X i ρ) R := by
  rw [clipped_cell_correspondence X i hρ R hz]
  exact and_congr_left (fun _ => sphericalClip_chart _ hρ hR hz)

/-- The singular planar radial part in physical chord coordinates has regular
value -log ρ. The identity holds for all nonzero radii in the open hemisphere. -/
theorem physical_log_conversion (x : Point) {ρ : ℝ} (hρ : 0<ρ) {z : ℂ} (hz : z ≠ 0) (hsmall : ‖z‖<1) :
    -log (siteRadius ρ x (chartPoint (-x) z)) + log (dist (chartPoint (-x) z) x) =
      -log ρ + log (1-‖z‖^2) - log (chartScale z) := by
  have h0 : chartPoint (-x) 0 = x := by simp [chartPoint_zero]
  have hd : 0<1-‖z‖^2 := by nlinarith [mul_pos (sub_pos.mpr hsmall) (by positivity : 0<1+‖z‖)]
  rw [siteRadius_chart,show dist (chartPoint (-x) z) x = _ from by simpa only [h0] using chartPoint_dist (-x) z 0]
  simp only [chartScale_zero,mul_one,sub_zero]
  rw [gnomonicRadius,log_div (by positivity) hd.ne',log_mul (by positivity) (norm_ne_zero_iff.mpr hz),
    log_mul (by norm_num) hρ.ne',log_mul (div_ne_zero (by norm_num) (chartScale_pos z).ne') (norm_ne_zero_iff.mpr hz),
    log_div (by norm_num) (chartScale_pos _).ne']
  ring

theorem physical_log_conversion_limit (x : Point) {ρ : ℝ} (hρ : 0<ρ) :
    Tendsto (fun z : ℂ => -log (siteRadius ρ x (chartPoint (-x) z)) + log (dist (chartPoint (-x) z) x))
      (𝓝[≠] 0) (𝓝 (-log ρ)) := by
  have hs : ContinuousAt (fun z : ℂ => -log ρ+log (1-‖z‖^2)-log (chartScale z)) 0 := by
    unfold chartScale
    fun_prop (disch := norm_num)
  have ht := hs.continuousWithinAt (s := ({0}:Set ℂ)ᶜ) |>.tendsto
  apply (show Tendsto _ (𝓝[≠] (0:ℂ)) (𝓝 (-log ρ)) from by simpa using ht).congr'
  have hsmall : ∀ᶠ z : ℂ in 𝓝[≠] 0, ‖z‖<1 := mem_nhdsWithin_of_mem_nhds <|
    continuous_norm.continuousAt.eventually_lt continuousAt_const (by simp)
  filter_upwards [self_mem_nhdsWithin,hsmall] with z hn hz
  exact (physical_log_conversion x hρ hn hz).symm

end SphericalLogEnergy

namespace SphericalLogEnergy.Sector
def rayHarmonic (r : ℝ) := ∑' k : ℕ, latticeHarmonic (6*(k+1))*r^(6*(k+1))*(-1)^(k+1)
def rayValue (r : ℝ) := singularRadial r+coreShift+rayHarmonic r

/-- The trace on either bordering ray only uses its physical endpoint radius. -/
theorem trial_on_shared_ray {d m w θ : ℝ} (hw : w ≠ 0) (hθ : θ = m+w ∨ θ = m-w) (r : ℝ) :
    trial d m w r θ = rayValue r+(r/sectorLength d θ)^2*(edgeTrace (sectorLength d θ)-rayValue (sectorLength d θ)) := by
  have h : (θ-m)/w = 1 ∨ (θ-m)/w = -1 := by
    rcases hθ with rfl|rfl
    · left; field_simp; ring
    · right; field_simp; ring
  simp only [trial,trialRegular,angular_harmonic_on_rays _ _ h,rayHarmonic,rayValue]
  ring

theorem adjacent_straight_sectors_agree {d m w θ d' m' w' θ' : ℝ}
    (hw : w ≠ 0) (hθ : θ = m+w ∨ θ = m-w) (hw' : w' ≠ 0) (hθ' : θ' = m'+w' ∨ θ' = m'-w')
    (he : sectorLength d θ = sectorLength d' θ') (r : ℝ) :
    trial d m w r θ = trial d' m' w' r θ' := by
  rw [trial_on_shared_ray hw hθ,trial_on_shared_ray hw' hθ',he]

/-- Opposite cells use the same trial value at every point of their common facet. -/
theorem physical_facet_agrees {N : ℕ} (X : Configuration N) {i j : Fin N} {y : Point} {ρ d m w θ d' m' w' θ' : ℝ}
    (hi : y ∈ voronoiCell X i) (hj : y ∈ voronoiCell X j)
    (hL : sectorLength d θ = siteRadius ρ (X i) y) (hL' : sectorLength d' θ' = siteRadius ρ (X j) y)
    (hn : siteRadius ρ (X i) y ≠ 0) :
    trial d m w (siteRadius ρ (X i) y) θ = trial d' m' w' (siteRadius ρ (X j) y) θ' := by
  rw [← hL,← hL',trial_on_facet (hL.trans_ne hn),trial_on_facet]
  · rw [hL,hL',siteRadius_agrees X hi hj]
  · rwa [hL',← siteRadius_agrees X hi hj]

end SphericalLogEnergy.Sector
