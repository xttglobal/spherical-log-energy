/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ClippedAngularPartition
import ClippedCircleCompatibility
import GnomonicRayCalculus
import SphericalPolarGradient

noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace SphericalLogEnergy
open Sector

private theorem site_nonzero {N : ℕ} (hN : 0<N) {X : Configuration N} (hs : Separated X (2/sqrt N))
    (i : Fin N) {a : ℂ} (ha : a ∈ siteSet X i (densityScale N)) : a≠0 := by
  have hh := effectiveSites_separated_from_origin hN hs i a ((effectiveSites_finite ..).mem_toFinset.mp ha)
  rintro rfl; rw [norm_zero] at hh; exact (not_le.mpr (by positivity)) hh

private theorem clip_pos : 0<clipRadius := by unfold clipRadius radiusSq; positivity

theorem unique_circle_is_locally_circle {S : Finset ℂ} (hn : ∀ a ∈ S, a≠0) {R : ℝ} (hR : 0<R) {θ : ℝ}
    (hc : meridianUnit θ ∈ circleDirections S R)
    (hu : ∃! k, meridianUnit θ ∈ sectorDirections S R k) :
    ∀ᶠ t in 𝓝 θ, meridianUnit t ∈ circleDirections S R := by
  obtain ⟨k,hk,huniq⟩ := hu
  have hk' : none=k := huniq none hc
  have hne (a : S) : meridianUnit θ ∉ facetDirections S R a := fun h => Option.some_ne_none a ((huniq (some a) h).trans hk'.symm)
  have he (a : S) : ∀ᶠ t in 𝓝 θ, meridianUnit t ∉ facetDirections S R a :=
    (meridianUnit_hasDerivAt θ).continuousAt.tendsto.eventually ((facetDirections_compact S hR a).isClosed.isOpen_compl.mem_nhds (hne a))
  filter_upwards [Filter.eventually_all.mpr he] with t ht
  rcases cellExit_active S hn hR (meridianUnit t) with hc|⟨a,ha,hab⟩
  · exact ⟨norm_meridianUnit _,hc⟩
  · exact (ht ⟨a,ha⟩ ⟨norm_meridianUnit _,hab⟩).elim

theorem placed_on_circle_sector {N : ℕ} (hN : 0<N) {X : Configuration N} (hx : Function.Injective X) (hs : Separated X (2/sqrt N))
    (i : Fin N) {s θ : ℝ} (hsl : 0<s) (hsh : s<1)
    (hc : meridianUnit θ ∈ circleDirections (siteSet X i (densityScale N)) clipRadius)
    (hcut : gnomonicRadius (densityScale N) s≤clipRadius) :
    placedTrial hN X (polarChart (-(X i)) s θ)=vertexTrace (gnomonicRadius (densityScale N) s) := by
  have hslope : 0<gnomonicRadius (densityScale N) s := by
    unfold gnomonicRadius densityScale
    exact div_pos (by positivity) (by nlinarith [mul_pos (sub_pos.mpr hsh) (show 0<1+s by linarith)])
  rw [polarChart,placed_on_ray hN hx hs i hsl hsh hc.1 (hcut.trans_eq hc.2.symm)]
  exact clippedTrialRay_on_circle (fun _ ha => site_nonzero hN hs i ha) hc.1 hc.2 hslope hcut

theorem circle_sector_derivatives {N : ℕ} (hN : 0<N) {X : Configuration N} (hx : Function.Injective X) (hs : Separated X (2/sqrt N))
    (i : Fin N) {s θ : ℝ} (hsl : 0<s) (hsh : s<1)
    (hc : meridianUnit θ ∈ circleDirections (siteSet X i (densityScale N)) clipRadius)
    (hu : ∃! k, meridianUnit θ ∈ sectorDirections (siteSet X i (densityScale N)) clipRadius k)
    (hcut : gnomonicRadius (densityScale N) s<clipRadius) :
    let ρ := densityScale N
    deriv (fun v => placedTrial hN X (polarChart (-(X i)) v θ)) s=deriv vertexTrace (gnomonicRadius ρ s)*gnomonicSlope ρ s ∧
    deriv (fun t => placedTrial hN X (polarChart (-(X i)) s t)) θ=0 := by
  let ρ := densityScale N
  have hρ : 0<ρ := by unfold ρ densityScale; positivity
  have hrad : (fun v => placedTrial hN X (polarChart (-(X i)) v θ)) =ᶠ[𝓝 s] (fun v => vertexTrace (gnomonicRadius ρ v)) := by
    have ht := (hasDerivAt_gnomonicRadius ρ ⟨hsl.le,hsh⟩).continuousAt
    filter_upwards [Ioo_mem_nhds hsl hsh,ht.eventually_lt continuousAt_const hcut] with v hv hvr
    exact placed_on_circle_sector hN hx hs i hv.1 hv.2 hc hvr.le
  have hang : (fun t => placedTrial hN X (polarChart (-(X i)) s t)) =ᶠ[𝓝 θ] (fun _ => vertexTrace (gnomonicRadius ρ s)) :=
    (unique_circle_is_locally_circle (fun a ha => site_nonzero hN hs i ha) clip_pos hc hu).mono
      (fun t ht => placed_on_circle_sector hN hx hs i hsl hsh ht hcut.le)
  exact ⟨hrad.deriv_eq.trans (deriv_comp_gnomonicRadius hρ ⟨hsl,hsh⟩ vertexTrace),hang.deriv_eq.trans (deriv_const ..)⟩

end SphericalLogEnergy
