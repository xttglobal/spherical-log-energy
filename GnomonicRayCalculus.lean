/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SphericalExposedFacets
import SphericalRayCoordinates

noncomputable section
open Set Filter Real MeasureTheory
open scoped Topology
namespace SphericalLogEnergy
open Sector

private theorem positive_den {s : ℝ} (hs : s ∈ Ico 0 1) : 0<1-s^2 := by
  nlinarith [mul_pos (sub_pos.mpr hs.2) (by linarith [hs.1] : 0<1+s)]

theorem gnomonicRadius_strictMono {ρ : ℝ} (hρ : 0<ρ) : StrictMonoOn (gnomonicRadius ρ) (Ico 0 1) := by
  intro s hs t ht hst
  unfold gnomonicRadius
  apply (div_lt_div_iff₀ (positive_den hs) (positive_den ht)).mpr
  have h : 0<(2*ρ)*(t-s)*(1+s*t) := mul_pos (mul_pos (by positivity) (sub_pos.mpr hst)) (by nlinarith [mul_nonneg hs.1 ht.1])
  linarith only [show 2*ρ*t*(1-s^2)-2*ρ*s*(1-t^2)=(2*ρ)*(t-s)*(1+s*t) by ring,h]

theorem inverseGnomonicRadius_left {ρ s : ℝ} (hρ : 0<ρ) (hs : s ∈ Ico 0 1) :
    inverseGnomonicRadius ρ (gnomonicRadius ρ s)=s := by
  have hr : 0≤gnomonicRadius ρ s := div_nonneg (mul_nonneg (by positivity) hs.1) (positive_den hs).le
  obtain ⟨hi,he⟩ := inverseGnomonicRadius_spec hρ hr
  exact (gnomonicRadius_strictMono hρ).injOn hi hs he

/-- On the punctured hemisphere the change of radial variable is a smooth
local inverse in both directions. Consequently the chain rule for the total
Lean derivative also applies when the scalar has a corner on a ray. -/
theorem deriv_comp_gnomonicRadius {ρ s : ℝ} (hρ : 0<ρ) (hs : s ∈ Ioo 0 1) (f : ℝ → ℝ) :
    deriv (fun v => f (gnomonicRadius ρ v)) s = deriv f (gnomonicRadius ρ s)*gnomonicSlope ρ s := by
  let r := gnomonicRadius ρ s
  have hs' : s ∈ Ico 0 1 := ⟨hs.1.le,hs.2⟩
  have hr : 0<r := div_pos (mul_pos (by positivity) hs.1) (positive_den hs')
  by_cases hf : DifferentiableAt ℝ f r
  · exact (hf.hasDerivAt.comp s (hasDerivAt_gnomonicRadius ρ hs')).deriv
  have hi : DifferentiableAt ℝ (inverseGnomonicRadius ρ) r := by
    unfold inverseGnomonicRadius
    fun_prop (disch := positivity)
  have hn : ¬DifferentiableAt ℝ (fun v => f (gnomonicRadius ρ v)) s := by
    intro hd
    have hleft := inverseGnomonicRadius_left hρ hs'
    change inverseGnomonicRadius ρ r=s at hleft
    rw [←hleft] at hd
    have hd' := hd.comp r hi
    apply hf
    apply hd'.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact congrArg f (inverseGnomonicRadius_spec hρ (show 0<t from ht).le).2.symm
  rw [deriv_zero_of_not_differentiableAt hn,deriv_zero_of_not_differentiableAt hf,zero_mul]

/-- Radial change of variables for an arbitrary real integrand, including the
measurable energy density of a Lipschitz sector. -/
theorem gnomonic_radial_integral {ρ l u : ℝ} (hρ : 0<ρ) (hl : 0≤l) (hlU : l≤u) (hu : u<1) (g : ℝ → ℝ) :
    (∫ s in l..u, g (gnomonicRadius ρ s)*gnomonicSlope ρ s) = ∫ r in gnomonicRadius ρ l..gnomonicRadius ρ u, g r := by
  have hc (s : ℝ) (hs : s ∈ uIcc l u) : s ∈ Ico 0 1 := by
    rw [uIcc_of_le hlU] at hs
    exact ⟨hl.trans hs.1,hs.2.trans_lt hu⟩
  have hd (s : ℝ) (hs : s ∈ Ioo (min l u) (max l u)) : s ∈ Ico 0 1 := by
    rw [min_eq_left hlU,max_eq_right hlU] at hs
    exact ⟨hl.trans hs.1.le,hs.2.trans hu⟩
  apply intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := g)
    (fun s hs => (hasDerivAt_gnomonicRadius ρ (hc s hs)).continuousAt.continuousWithinAt)
    (fun s hs => hasDerivAt_gnomonicRadius ρ (hd s hs))
  intro s _
  unfold gnomonicSlope
  positivity

end SphericalLogEnergy
