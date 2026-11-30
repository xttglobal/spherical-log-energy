/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GnomonicRayCalculus
import SphericalPolarMeasure
import SphericalPlacedExterior
import SphericalStraightSector
import SphericalMetricErrors

noncomputable section
open Set Filter Real MeasureTheory
open scoped Classical Topology
namespace SphericalLogEnergy
open Sector

def angularExit (S : Finset ℂ) (θ : ℝ) := cellExit S clipRadius (meridianUnit θ)
def angularField (S : Finset ℂ) (θ r : ℝ) := clippedTrialRay S clipRadius (meridianUnit θ) r
def chartExit (ρ : ℝ) (S : Finset ℂ) (θ : ℝ) := inverseGnomonicRadius ρ (angularExit S θ)

private theorem clip_pos : 0<clipRadius := by unfold clipRadius radiusSq; positivity

theorem siteSet_nonzero {N : ℕ} (hN : 0<N) {X : Configuration N} (hs : Separated X (2/sqrt N)) (i : Fin N) {a : ℂ}
    (ha : a ∈ siteSet X i (densityScale N)) : a≠0 := by
  have h := effectiveSites_separated_from_origin hN hs i a ((effectiveSites_finite ..).mem_toFinset.mp ha)
  rintro rfl; rw [norm_zero] at h; exact (not_le.mpr (by positivity)) h

theorem angularExit_pos (S : Finset ℂ) (θ : ℝ) : 0<angularExit S θ := cellExit_pos S clip_pos _

theorem angularExit_continuous (S : Finset ℂ) : Continuous (angularExit S) :=
  (cellExit_continuous S clip_pos).comp (continuous_iff_continuousAt.mpr (fun θ => (meridianUnit_hasDerivAt θ).continuousAt))

theorem chartExit_spec {ρ : ℝ} (hρ : 0<ρ) (S : Finset ℂ) (θ : ℝ) :
    chartExit ρ S θ ∈ Ioo 0 1 ∧ gnomonicRadius ρ (chartExit ρ S θ)=angularExit S θ := by
  obtain ⟨h,he⟩ := inverseGnomonicRadius_spec hρ (angularExit_pos S θ).le
  exact ⟨⟨div_pos (angularExit_pos S θ) (by positivity),h.2⟩,he⟩

/-- The stereographic radial interval of a clipped nearest-site cell has exactly
the endpoint obtained from the finite planar arrangement, even for hemispheres
which intersect other sites' clips. -/
theorem clipped_cell_ray_iff {N : ℕ} (hN : 0<N) {X : Configuration N} (hs : Separated X (2/sqrt N)) (i : Fin N)
    {s : ℝ} (hs₀ : 0≤s) (θ : ℝ) :
    polarChart (-(X i)) s θ ∈ voronoiCell X i ∩ sphericalClip (X i) (densityScale N) clipRadius ↔
      s≤chartExit (densityScale N) (siteSet X i (densityScale N)) θ := by
  let ρ := densityScale N
  let S := siteSet X i ρ
  let u := meridianUnit θ
  have hu := norm_meridianUnit θ
  have hρ : 0<ρ := by unfold ρ densityScale; positivity
  have hz : ‖s • u‖=s := by simp [u,hu,abs_of_nonneg hs₀]
  obtain ⟨hU,hEU⟩ := chartExit_spec hρ S θ
  have hiff (hsmall : s<1) : polarChart (-(X i)) s θ ∈ sphericalClip (X i) ρ clipRadius ∩ voronoiCell X i ↔
      gnomonicRadius ρ s≤angularExit S θ := by
    have hr : 0≤gnomonicRadius ρ s := by rw [←hz,←gnomonic_norm hρ (hz.trans_lt hsmall)]; exact norm_nonneg _
    rw [polarChart,clipped_spherical_cell_chart X i hρ clip_pos.le (hz.trans_lt hsmall),gnomonic_on_ray hu hs₀]
    have hh := clipped_cell_on_ray S (fun _ h => siteSet_nonzero hN hs i h) clip_pos hu hr
    simpa only [S,siteSet,Set.Finite.coe_toFinset,angularExit] using hh
  have hp : polarChart (-(X i)) s θ ∈ sphericalClip (X i) ρ clipRadius → s<1 := by
    intro hh
    have hconst : 0<1/gnomonicFactor ρ clipRadius := by unfold gnomonicFactor; positivity
    have hpos := hconst.trans_le hh
    change 0<siteCosine (X i) (chartPoint (-(X i)) (s • u)) at hpos
    rw [siteCosine_chart,hz] at hpos
    have hd := (div_pos_iff_of_pos_right (by positivity : 0<1+s^2)).mp hpos
    nlinarith [sq_nonneg (s-1)]
  constructor
  · rintro ⟨hv,hc⟩
    have ht := hp hc
    apply (gnomonicRadius_strictMono hρ).le_iff_le ⟨hs₀,ht⟩ ⟨hU.1.le,hU.2⟩ |>.mp
    rw [hEU]
    exact (hiff ht).mp ⟨hc,hv⟩
  · intro h
    have hsmall := h.trans_lt hU.2
    have hr := (gnomonicRadius_strictMono hρ).monotoneOn ⟨hs₀,hsmall⟩ ⟨hU.1.le,hU.2⟩ h
    rw [hEU] at hr
    exact ((hiff hsmall).mpr hr).symm

theorem angular_field_derivatives {N : ℕ} (hN : 0<N) {X : Configuration N} (hx : Function.Injective X)
    (hs : Separated X (2/sqrt N)) (i : Fin N) {s θ : ℝ} (hs₀ : 0<s)
    (hcut : s<chartExit (densityScale N) (siteSet X i (densityScale N)) θ) :
    let S := siteSet X i (densityScale N)
    let ρ := densityScale N
    let r := gnomonicRadius ρ s
    deriv (fun v => placedTrial hN X (polarChart (-(X i)) v θ)) s = deriv (angularField S θ) r*gnomonicSlope ρ s ∧
    deriv (fun v => placedTrial hN X (polarChart (-(X i)) s v)) θ = deriv (fun t => angularField S t r) θ := by
  let ρ := densityScale N
  let S := siteSet X i ρ
  have hρ : 0<ρ := by unfold ρ densityScale; positivity
  obtain ⟨hU,he⟩ := chartExit_spec hρ S θ
  have hs₁ := hcut.trans hU.2
  have hg : gnomonicRadius ρ s < angularExit S θ := ((gnomonicRadius_strictMono hρ) ⟨hs₀.le,hs₁⟩ ⟨hU.1.le,hU.2⟩ hcut).trans_eq he
  have hD := (hasDerivAt_gnomonicRadius ρ ⟨hs₀.le,hs₁⟩).continuousAt
  have hrad : (fun v => placedTrial hN X (polarChart (-(X i)) v θ)) =ᶠ[𝓝 s] (fun v => angularField S θ (gnomonicRadius ρ v)) := by
    filter_upwards [Ioo_mem_nhds hs₀ hs₁,hD.eventually_lt continuousAt_const hg] with v hv hR
    exact placed_on_ray hN hx hs i hv.1 hv.2 (norm_meridianUnit θ) hR.le
  have hang : (fun t => placedTrial hN X (polarChart (-(X i)) s t)) =ᶠ[𝓝 θ] (fun t => angularField S t (gnomonicRadius ρ s)) := by
    filter_upwards [continuousAt_const.eventually_lt (angularExit_continuous S).continuousAt hg] with t ht
    exact placed_on_ray hN hx hs i hs₀ hs₁ (norm_meridianUnit t) ht.le
  exact ⟨hrad.deriv_eq.trans (deriv_comp_gnomonicRadius hρ ⟨hs₀,hs₁⟩ _),hang.deriv_eq⟩

end SphericalLogEnergy
